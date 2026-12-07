import json
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import os

def analyze_anomalies():
    print("[*] Loading Anomaly Dataset...")
    with open('anomalies_found.json', 'r') as f:
        data = json.load(f)
        
    x = np.array(data['metadata']['x'])
    anomalies = data['anomalies']
    
    if not anomalies:
        print("No anomalies found to analyze.")
        return
        
    # Sort by transmission to get the best one
    anomalies = sorted(anomalies, key=lambda a: a['transmission'], reverse=True)
    best = anomalies[0]
    
    print(f"[*] Analyzing Best Anomaly (Index {best['index']})")
    print(f"    Transmission: {best['transmission']:.4f}")
    print(f"    Total Area: {best['area']:.2f}")
    
    V_profile = np.array(best['V_profile'])
    
    # Let's also calculate the Fourier Transform of the potential inside the barrier
    mask = (x >= -1.5) & (x <= 1.5)
    V_core = V_profile[mask]
    
    fft_vals = np.abs(np.fft.rfft(V_core))
    fft_freqs = np.fft.rfftfreq(len(V_core), d=(x[1]-x[0]))
    
    plt.figure(figsize=(12, 5))
    
    # Plot 1: The Potential Landscape
    plt.subplot(1, 2, 1)
    plt.plot(x, V_profile, 'b-', linewidth=1.5)
    plt.fill_between(x, 0, V_profile, color='blue', alpha=0.1)
    plt.axhline(y=1.0, color='r', linestyle='--', label='Particle Energy (E=1.0)')
    plt.xlim(-2.5, 2.5)
    plt.title(f'Anomalous Barrier Profile\n$T = {best["transmission"]*100:.1f}\%$')
    plt.xlabel('Position (x)')
    plt.ylabel('Potential Energy V(x)')
    plt.legend()
    plt.grid(True, alpha=0.3)
    
    # Plot 2: The Hidden Structure (Fourier Spectrum)
    plt.subplot(1, 2, 2)
    plt.plot(fft_freqs[1:], fft_vals[1:], 'g-', linewidth=2) # skip DC component
    plt.title('Hidden Structure (Fourier Transform)')
    plt.xlabel('Spatial Frequency')
    plt.ylabel('Amplitude')
    plt.grid(True, alpha=0.3)
    
    plt.suptitle('Data-Driven Discovery: Environment-Assisted Quantum Transport', fontsize=16)
    plt.tight_layout()
    
    os.makedirs('paper/figures', exist_ok=True)
    plot_path = 'paper/figures/anomaly_analysis.png'
    plt.savefig(plot_path, dpi=300)
    print(f"[*] Plot saved to {plot_path}")
    
if __name__ == "__main__":
    analyze_anomalies()
