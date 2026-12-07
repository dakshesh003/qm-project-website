#!/usr/bin/env python3
"""
Area-Normalized Barrier Comparison Study
=========================================
Reviewer question: if all five barrier shapes are normalized to the SAME
integrated area ∫V(x)dx, does the barrier shape still produce orders-of-
magnitude differences in tunneling transmission?

Method
------
1.  Compute the original area and transmission for each shape at V0=5, W=3.
2.  Scale V0 for each non-rectangular shape so that its area matches
    A_rect = V0 * W = 15.0 (rectangular is the reference).
3.  Recompute transmission with the scaled V0.
4.  Compute WKB Gamow exponents at E=1.0 for the normalized barriers.
"""

import sys, os, math, json

# ── Imports from project ──────────────────────────────────────────────
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..")))
from sweep_shape_factor import calculate_transmission, generate_barrier
from verify_pure_python import linspace

# ── Parameters ────────────────────────────────────────────────────────
N     = 800
x_min = -10.0
x_max =  10.0
W     =   3.0
V0    =   5.0
E     =   1.0   # particle energy for Gamow exponent
A_rect_target = V0 * W   # = 15.0

shapes = ["Rectangular", "Parabolic", "Triangular", "Gaussian", "Exponential"]
x = linspace(x_min, x_max, N)
dx = x[1] - x[0]

# ── Helper: numerical trapezoidal area ────────────────────────────────
def trap_area(V):
    """Trapezoidal-rule integral of V(x) over the grid."""
    s = 0.5 * (V[0] + V[-1])
    for i in range(1, len(V) - 1):
        s += V[i]
    return s * dx

# ── Helper: WKB Gamow exponent γ = √2 ∫ √(V(x)-E) dx  (classically forbidden region) ─
def gamow_exponent(V, E):
    """Compute WKB Gamow exponent γ = sqrt(2) * ∫ sqrt(V(x)-E) dx
    integrated over the classically forbidden region where V(x) > E."""
    s = 0.0
    for i in range(len(x)):
        diff = V[i] - E
        if diff > 0:
            s += math.sqrt(diff)
    return math.sqrt(2.0) * s * dx

# ══════════════════════════════════════════════════════════════════════
#  1. ORIGINAL COMPARISON  (same V0=5, W=3)
# ══════════════════════════════════════════════════════════════════════
original_results = []
print("=" * 75)
print("ORIGINAL BARRIERS  (V0 = {:.1f}, W = {:.1f})".format(V0, W))
print("-" * 75)
print(f"{'Shape':>14s} {'Area':>10s} {'T':>14s} {'log10(T)':>10s}")
print("-" * 75)

area_by_shape = {}
for shape in shapes:
    V = generate_barrier(shape, x, W, V0)
    area = trap_area(V)
    T = calculate_transmission(E, x, V)
    logT = math.log10(T) if T > 1e-300 else -300.0
    area_by_shape[shape] = area
    original_results.append({
        "shape": shape,
        "area": round(area, 6),
        "T": T,
        "logT": round(logT, 6),
    })
    print(f"{shape:>14s} {area:10.4f} {T:14.6e} {logT:10.4f}")

print()

# ══════════════════════════════════════════════════════════════════════
#  2. AREA-NORMALIZED COMPARISON
# ══════════════════════════════════════════════════════════════════════
normalized_results = []
print("=" * 75)
print("AREA-NORMALIZED BARRIERS  (target area = {:.1f})".format(A_rect_target))
print("-" * 75)
print(f"{'Shape':>14s} {'V0_scaled':>10s} {'Area':>10s} {'T':>14s} {'log10(T)':>10s} {'gamma':>10s}")
print("-" * 75)

for shape in shapes:
    alpha = A_rect_target / area_by_shape[shape]
    V0_scaled = V0 * alpha

    V_norm = generate_barrier(shape, x, W, V0_scaled)
    area_check = trap_area(V_norm)
    T = calculate_transmission(E, x, V_norm)
    logT = math.log10(T) if T > 1e-300 else -300.0
    gamma = gamow_exponent(V_norm, E)

    normalized_results.append({
        "shape": shape,
        "V0_scaled": round(V0_scaled, 6),
        "area": round(area_check, 6),
        "T": T,
        "logT": round(logT, 6),
        "gamma": round(gamma, 6),
    })
    print(f"{shape:>14s} {V0_scaled:10.4f} {area_check:10.4f} {T:14.6e} {logT:10.4f} {gamma:10.4f}")

print()

# ══════════════════════════════════════════════════════════════════════
#  3. RATIO COMPARISON
# ══════════════════════════════════════════════════════════════════════
T_rect_orig = original_results[0]["T"]
T_rect_norm = normalized_results[0]["T"]

print("=" * 75)
print("RATIO ANALYSIS:  T_shape / T_rectangular")
print("-" * 75)
print(f"{'Shape':>14s} {'Ratio (orig)':>14s} {'Ratio (norm)':>14s}")
print("-" * 75)
for i, shape in enumerate(shapes):
    r_orig = original_results[i]["T"] / T_rect_orig if T_rect_orig > 0 else float('inf')
    r_norm = normalized_results[i]["T"] / T_rect_norm if T_rect_norm > 0 else float('inf')
    print(f"{shape:>14s} {r_orig:14.4e} {r_norm:14.4e}")
print()

# ══════════════════════════════════════════════════════════════════════
#  4. SAVE JSON
# ══════════════════════════════════════════════════════════════════════
output = {
    "original":   original_results,
    "normalized": normalized_results,
}
json_path = os.path.join(os.path.dirname(__file__), "area_normalized_data.json")
with open(json_path, "w") as f:
    json.dump(output, f, indent=2)
print(f"Results saved to {json_path}")
