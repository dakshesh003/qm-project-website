import numpy as np
import time
import json
import os

def run_anomaly_hunt(num_barriers=10000, N=500, L=5.0, E=1.0, V0=5.0, W=3.0):
    print(f"[*] Initializing Anomaly Hunt: {num_barriers} random barrier profiles...")
    
    # 1. Setup Grid
    x = np.linspace(-L, L, N)
    dx = x[1] - x[0]
    
    # 2. Generate Base Barriers
    V = np.zeros((num_barriers, N))
    barrier_mask = (x >= -W/2) & (x <= W/2)
    
    # Base height is V0
    V[:, barrier_mask] = V0
    
    # 3. Inject Massive Structural Disorder (The Anomaly Source)
    # We add random Fourier components, noise, and defects to the barrier region
    np.random.seed(42)
    
    for i in range(num_barriers):
        if i % 1000 == 0 and i > 0:
            print(f"    Generated {i} profiles...")
            
        # Add smooth structural variations (random sine waves)
        freqs = np.random.uniform(1, 10, size=5)
        amps = np.random.uniform(-V0, V0, size=5)
        for f, a in zip(freqs, amps):
            V[i, barrier_mask] += a * np.sin(f * x[barrier_mask] + np.random.uniform(0, 2*np.pi))
            
        # Add sharp defects / atomic impurities (Gaussian dips)
        num_defects = np.random.randint(1, 8)
        for _ in range(num_defects):
            pos = np.random.uniform(-W/2 + 0.2, W/2 - 0.2)
            depth = np.random.uniform(-V0 - 3, V0 + 3) # Can go negative (deep attractive defect)
            width = np.random.uniform(0.05, 0.2)
            V[i] += depth * np.exp(-((x - pos)**2)/(2*width**2))
            
    # Clip the potential so it doesn't go below 0 outside the barrier? No, defects are inside.
    # Keep V = 0 outside exactly to allow perfect incoming/outgoing waves.
    V[:, ~barrier_mask] = 0.0
    
    # Calculate Integrated Area for each
    area = np.sum(V, axis=1) * dx

    # 4. Vectorized Backward Integration (Calculating 10,000 Transmissions simultaneously)
    print("\n[*] Blasting potentials with Vectorized Transfer Matrix Solver...")
    t0 = time.time()
    
    k = np.sqrt(2 * E) + 0j
    
    psi = np.zeros((num_barriers, N), dtype=complex)
    psi[:, -1] = np.exp(1j * k * x[-1])
    psi[:, -2] = np.exp(1j * k * x[-2])
    
    dx2_2 = 2 * dx**2
    
    # We iterate backwards
    for j in range(N-2, 0, -1):
        psi[:, j-1] = 2*psi[:, j] - psi[:, j+1] + dx2_2 * (V[:, j] - E) * psi[:, j]
        
    denom = 2j * np.sin(k.real * dx)
    A = (psi[:, 1] * np.exp(-1j * k * x[0]) - psi[:, 0] * np.exp(-1j * k * x[1])) / denom
    
    T = 1.0 / (np.abs(A)**2)
    
    t1 = time.time()
    print(f"[*] Computed {num_barriers} Transmissions in {t1-t0:.2f} seconds! (Massive speedup)")
    
    # 5. Hunt for Anomalies
    print("\n[*] Hunting Statistical Anomalies...")
    # Normal rectangular barrier of V0=5, W=3 has T ~ 1e-7 and Area = 15.
    
    anomalies = []
    max_T = 0
    best_idx = -1
    
    for i in range(num_barriers):
        # We define an anomaly as having high area (lots of barrier) but massive transmission
        if area[i] > 10.0 and T[i] > 0.1:
            anomalies.append({
                "index": i,
                "transmission": float(T[i]),
                "area": float(area[i]),
                "V_profile": V[i].tolist()
            })
        
        if T[i] > max_T and area[i] > 10.0:
            max_T = T[i]
            best_idx = i
            
    print(f"    Found {len(anomalies)} extreme anomalies (T > 10% despite huge barrier mass) out of {num_barriers}.")
    if best_idx != -1:
        print(f"    BEST ANOMALY: Index {best_idx} | Area = {area[best_idx]:.2f} | T = {T[best_idx]:.6f}")
        
    # Save the anomalies for Phase 2 analysis
    with open('anomalies_found.json', 'w') as f:
        json.dump({
            "metadata": {"N": N, "L": L, "dx": dx, "E": E, "x": x.tolist()},
            "anomalies": anomalies
        }, f)
        
    print("\n[+] Data pipeline complete. Anomalies saved to 'anomalies_found.json'")
    
if __name__ == "__main__":
    run_anomaly_hunt(num_barriers=10000)
