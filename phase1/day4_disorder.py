import math
import random
from verify_pure_python import linspace, solve_schrodinger, ascii_plot

def disordered_lattice_potential(x, num_atoms=10, spacing=1.5, base_depth=15.0, disorder_strength=10.0, sigma=0.4):
    """
    Simulates a 1D crystal lattice with random disorder (Anderson Localization).
    Each atom has a random depth, simulating impurities or glass-like structures.
    """
    start_pos = - (num_atoms - 1) * spacing / 2.0
    atom_positions = [start_pos + i * spacing for i in range(num_atoms)]
    
    # Generate random depths for each atom (this is the "chaos")
    # Using a fixed seed for reproducible demonstration, but the concept is randomness
    random.seed(42) 
    atom_depths = [base_depth + random.uniform(-disorder_strength, disorder_strength) for _ in range(num_atoms)]
    
    V = []
    for xi in x:
        v_xi = 0.0
        for pos, depth in zip(atom_positions, atom_depths):
            v_xi -= depth * math.exp(-(xi - pos)**2 / (2 * sigma**2))
        V.append(v_xi)
    return V, atom_depths

if __name__ == "__main__":
    print("\n" + "=" * 66)
    print("  DAY 4 (Part 2): ANDERSON LOCALIZATION (CHAOS & DISORDER)")
    print("=" * 66)
    
    N = 800
    num_atoms = 10
    x = linspace(-10, 10, N)
    
    print(f"\n[1] Generating Disordered Lattice (num_atoms={num_atoms})")
    V, depths = disordered_lattice_potential(x, num_atoms=num_atoms, spacing=1.5, base_depth=15.0, disorder_strength=12.0)
    
    print("\nRandom atom depths (The Chaos):")
    for i, d in enumerate(depths):
        print(f"  Atom {i}: Depth = {d:.2f}")
        
    ascii_plot(x, V, width=70, height=12, title="V(x): Disordered Lattice (Notice the uneven wells)")
    
    print(f"\n[2] Solving Schrödinger Equation...")
    energies, wavefunctions, _ = solve_schrodinger(x, V, num_states=5)
    
    print("\n[3] Energy Levels:")
    for i, E in enumerate(energies):
        print(f"  State {i}: E = {E:.4f}")
        
    print("\n[4] Visualizing Wavefunctions (Observe the Localization!):")
    print("  Unlike a perfect crystal where the wave spreads out,")
    print("  here the electron gets trapped in just one or two wells!")
    
    ascii_plot(x, wavefunctions[0], width=70, height=12, 
               title=f"State 0 (Ground) | E = {energies[0]:.4f} | TRAPPED!", zero_line=True)
    ascii_plot(x, wavefunctions[1], width=70, height=12, 
               title=f"State 1 (1st Ex) | E = {energies[1]:.4f} | TRAPPED!", zero_line=True)
    ascii_plot(x, wavefunctions[2], width=70, height=12, 
               title=f"State 2 (2nd Ex) | E = {energies[2]:.4f} | TRAPPED!", zero_line=True)
