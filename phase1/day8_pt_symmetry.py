import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import os

def solve_pt_well(gamma, N=200, L=1.0):
    """
    Solves the 1D PT-symmetric square well.
    V(x) = -i*gamma for x < 0 (Loss)
    V(x) = +i*gamma for x > 0 (Gain)
    """
    dx = 2 * L / N
    x = np.linspace(-L+dx, L-dx, N-1)
    
    # Kinetic energy matrix (H_ii = 1/dx^2, H_ij = -1/(2dx^2))
    diag = np.ones(N-1) / (dx**2)
    off_diag = -np.ones(N-2) / (2 * dx**2)
    T = np.diag(diag) + np.diag(off_diag, k=1) + np.diag(off_diag, k=-1)
    
    # PT-Symmetric Potential
    V = np.zeros(N-1, dtype=complex)
    for i, pos in enumerate(x):
        if pos < -1e-10:
            V[i] = -1j * gamma
        elif pos > 1e-10:
            V[i] = 1j * gamma
        else:
            V[i] = 0.0j
            
    H = T + np.diag(V)
    
    # Find eigenvalues
    energies, _ = np.linalg.eig(H)
    
    # Sort eigenvalues by real part
    idx = np.argsort(energies.real)
    energies = energies[idx]
    
    return energies

def generate_pt_data():
    print("=== PT SYMMETRY: DISCOVERING THE EXCEPTIONAL POINT ===")
    gammas = np.linspace(0, 5, 100)
    
    e0_real, e1_real = [], []
    e0_imag, e1_imag = [], []
    
    for g in gammas:
        E = solve_pt_well(g, N=100, L=1.0)
        
        # We track the two lowest energy levels
        e0_real.append(E[0].real)
        e0_imag.append(E[0].imag)
        e1_real.append(E[1].real)
        e1_imag.append(E[1].imag)

    # Plotting the Phase Transition
    plt.figure(figsize=(12, 6))
    
    # Real parts
    plt.subplot(1, 2, 1)
    plt.plot(gammas, e0_real, 'b-', linewidth=2, label='$E_0$ (Real)')
    plt.plot(gammas, e1_real, 'r-', linewidth=2, label='$E_1$ (Real)')
    plt.axvline(x=2.2, color='k', linestyle='--', alpha=0.5, label='Exceptional Point (Approx)')
    plt.xlabel('Gain/Loss Strength ($\gamma$)')
    plt.ylabel('Real Part of Energy')
    plt.title('Energy Levels (Real Part)')
    plt.legend()
    plt.grid(True, alpha=0.3)
    
    # Imaginary parts
    plt.subplot(1, 2, 2)
    plt.plot(gammas, e0_imag, 'b-', linewidth=2, label='$E_0$ (Imag)')
    plt.plot(gammas, e1_imag, 'r-', linewidth=2, label='$E_1$ (Imag)')
    plt.axvline(x=2.2, color='k', linestyle='--', alpha=0.5, label='Exceptional Point')
    plt.xlabel('Gain/Loss Strength ($\gamma$)')
    plt.ylabel('Imaginary Part of Energy')
    plt.title('Energy Levels (Imaginary Part)')
    plt.legend()
    plt.grid(True, alpha=0.3)
    
    plt.suptitle('Spontaneous PT Symmetry Breaking in a 1D Complex Well', fontsize=16)
    plt.tight_layout()
    
    os.makedirs('paper/figures', exist_ok=True)
    plot_path = 'paper/figures/pt_symmetry_breaking.png'
    plt.savefig(plot_path, dpi=300)
    print(f"Plot saved successfully to {plot_path}")
    plt.close()

if __name__ == "__main__":
    generate_pt_data()
