import math
from verify_pure_python import linspace, solve_schrodinger, ascii_plot

def crystal_lattice_potential(x, num_atoms=5, spacing=2.0, depth=10.0, sigma=0.4):
    """
    Simulates a 1D crystal lattice. 
    Each atom is represented by an attractive Gaussian well.
    """
    # Center the lattice around x=0
    start_pos = - (num_atoms - 1) * spacing / 2.0
    atom_positions = [start_pos + i * spacing for i in range(num_atoms)]
    
    V = []
    for xi in x:
        # Sum the potential from all atoms at point xi
        v_xi = 0.0
        for pos in atom_positions:
            v_xi -= depth * math.exp(-(xi - pos)**2 / (2 * sigma**2))
        V.append(v_xi)
    return V

if __name__ == "__main__":
    print("\n" + "=" * 66)
    print("  DAY 4: PERIODIC POTENTIALS & ENERGY BANDS (SOLID STATE PHYSICS)")
    print("=" * 66)
    
    # 1. Setup the domain
    N = 800  # High resolution grid
    num_atoms = 5
    x = linspace(-8, 8, N)
    
    # 2. Generate the potential
    print(f"\n[1] Generating Crystal Lattice Potential (num_atoms={num_atoms})")
    V = crystal_lattice_potential(x, num_atoms=num_atoms, spacing=2.0, depth=15.0, sigma=0.5)
    
    # Plot the potential
    ascii_plot(x, V, width=70, height=12, title="V(x): 1D Crystal Lattice (5 Atoms)")
    
    # 3. Solve for energy states
    # We want to see at least 2 bands. Since there are 5 atoms, each band has ~5 states.
    # So we'll solve for the lowest 12 states to see Band 1, the Gap, and Band 2.
    num_states = 12
    print(f"\n[2] Solving Schrödinger Equation for {num_states} states...")
    energies, wavefunctions, _ = solve_schrodinger(x, V, num_states)
    
    # 4. Analyze the Energy Bands
    print("\n[3] Energy Levels (Observe the Band Structure!):")
    print("-" * 50)
    for i, E in enumerate(energies):
        band = "Band 1 (Valence)" if i < 5 else ("Band 2 (Conduction)" if i < 10 else "Higher states")
        print(f"  State {i:2d}: E = {E:9.4f}  |  {band}")
        if i == 4 or i == 9:
            print("  " + "-" * 46 + " <-- BAND GAP")
            
    # 5. Plot the wavefunctions for the bottom and top of Band 1
    print("\n[4] Visualizing Wavefunctions:")
    ascii_plot(x, wavefunctions[0], width=70, height=12, 
               title=f"State 0 (Bottom of Band 1) | E = {energies[0]:.4f}", zero_line=True)
    ascii_plot(x, wavefunctions[4], width=70, height=12, 
               title=f"State 4 (Top of Band 1)    | E = {energies[4]:.4f}", zero_line=True)
    ascii_plot(x, wavefunctions[5], width=70, height=12, 
               title=f"State 5 (Bottom of Band 2) | E = {energies[5]:.4f}", zero_line=True)
