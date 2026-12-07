import math
from verify_pure_python import solve_schrodinger, ascii_plot

def run_stark_effect():
    # Grid setup
    N = 500
    x_min, x_max = -10.0, 10.0
    dx = (x_max - x_min) / (N - 1)
    x = [x_min + i * dx for i in range(N)]

    print("\n=== THE STARK EFFECT: ATOM IN AN ELECTRIC FIELD ===")
    print("Simulating a finite square well with and without an external electric field.\n")

    # 1. Without Electric Field (Standard Well)
    V_no_field = []
    for pos in x:
        if abs(pos) < 2.0:
            V_no_field.append(0.0)
        else:
            V_no_field.append(10.0)
            
    energies_0, wfs_0, _ = solve_schrodinger(x, V_no_field, num_states=2)
    print(f"Ground State Energy (No Field): {energies_0[0]:.4f}")
    
    # 2. With Electric Field (V = -E_field * x)
    E_field = 1.5  # Electric field strength
    V_field = []
    for pos in x:
        if abs(pos) < 2.0:
            V_field.append(-E_field * pos)
        else:
            V_field.append(10.0 - E_field * pos)
            
    energies_E, wfs_E, _ = solve_schrodinger(x, V_field, num_states=2)
    print(f"Ground State Energy (With Field): {energies_E[0]:.4f}")
    print(f"Energy Shift (Stark Shift): {energies_E[0] - energies_0[0]:.4f}\n")
    
    print("Wavefunction shifted by the electric field! Plotting ground state:")
    ascii_plot(x, wfs_E[0])

if __name__ == "__main__":
    run_stark_effect()
