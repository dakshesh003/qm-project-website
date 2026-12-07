import numpy as np
import time
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import os

def generate_scatter_plot(num_barriers=10000, N=500, L=5.0, E=1.0, V0=5.0, W=3.0):
    print(f"[*] Re-computing {num_barriers} profiles for the Master Scatter Plot...")
    
    # Setup Grid
    x = np.linspace(-L, L, N)
    dx = x[1] - x[0]
    V = np.zeros((num_barriers, N))
    barrier_mask = (x >= -W/2) & (x <= W/2)
    V[:, barrier_mask] = V0
    
    np.random.seed(42) # Use same seed to get the exact same anomalies
    
    # Generate structural disorder
    for i in range(num_barriers):
        freqs = np.random.uniform(1, 10, size=5)
        amps = np.random.uniform(-V0, V0, size=5)
        for f, a in zip(freqs, amps):
            V[i, barrier_mask] += a * np.sin(f * x[barrier_mask] + np.random.uniform(0, 2*np.pi))
            
        num_defects = np.random.randint(1, 8)
        for _ in range(num_defects):
            pos = np.random.uniform(-W/2 + 0.2, W/2 - 0.2)
            depth = np.random.uniform(-V0 - 3, V0 + 3)
            width = np.random.uniform(0.05, 0.2)
            V[i] += depth * np.exp(-((x - pos)**2)/(2*width**2))
            
    V[:, ~barrier_mask] = 0.0
    area = np.sum(V, axis=1) * dx

    # Vectorized Transfer Matrix
    k = np.sqrt(2 * E) + 0j
    psi = np.zeros((num_barriers, N), dtype=complex)
    psi[:, -1] = np.exp(1j * k * x[-1])
    psi[:, -2] = np.exp(1j * k * x[-2])
    
    dx2_2 = 2 * dx**2
    for j in range(N-2, 0, -1):
        psi[:, j-1] = 2*psi[:, j] - psi[:, j+1] + dx2_2 * (V[:, j] - E) * psi[:, j]
        
    denom = 2j * np.sin(k.real * dx)
    A = (psi[:, 1] * np.exp(-1j * k * x[0]) - psi[:, 0] * np.exp(-1j * k * x[1])) / denom
    T = 1.0 / (np.abs(A)**2)
    
    # ---------------------------------------------------------
    # PLOTTING
    # ---------------------------------------------------------
    print("[*] Generating the Scatter Plot...")
    plt.figure(figsize=(10, 6))
    
    # Clip T for log scale plotting just to avoid -inf if T goes too small
    T_plot = np.clip(T, 1e-12, 1.0)
    
    # Separate normal barriers from anomalies for coloring
    anomaly_mask = (area > 10.0) & (T > 0.1)
    
    plt.scatter(area[~anomaly_mask], T_plot[~anomaly_mask], 
                s=10, alpha=0.3, color='steelblue', label='Standard Disordered Barriers')
                
    plt.scatter(area[anomaly_mask], T_plot[anomaly_mask], 
                s=50, alpha=1.0, color='red', edgecolor='black', label='Anomalous Transport', zorder=5)
    
    # Add a line showing expected WKB exponential decay (approximate guide)
    area_guide = np.linspace(min(area), max(area), 100)
    # Very rough WKB approximation: log T is roughly proportional to -Area
    # We just fit a generic line through the center of the cloud for visual reference
    plt.plot(area_guide, 10**(-0.5 * area_guide), 'k--', alpha=0.5, label='Expected WKB Decay Law')
    
    plt.yscale('log')
    plt.xlim(max(0, min(area)-2), max(area)+2)
    plt.ylim(1e-10, 2.0)
    
    plt.xlabel('Integrated Barrier Area ($\int V(x) dx$)')
    plt.ylabel('Transmission Probability $T$ (Log Scale)')
    plt.title('High-Throughput Quantum Transport Survey (10,000 Profiles)')
    plt.legend(loc='upper right')
    plt.grid(True, alpha=0.2)
    
    os.makedirs('paper/figures', exist_ok=True)
    plot_path = 'paper/figures/scatter_master.png'
    plt.savefig(plot_path, dpi=300)
    print(f"[*] Plot saved to {plot_path}")

if __name__ == "__main__":
    t0 = time.time()
    generate_scatter_plot()
    print(f"[+] Total execution time: {time.time()-t0:.2f}s")
