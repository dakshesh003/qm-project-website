import json
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import os

def analyze_all_anomalies():
    print("[*] Loading Anomaly Dataset...")
    with open('anomalies_found.json', 'r') as f:
        data = json.load(f)
        
    x = np.array(data['metadata']['x'])
    anomalies = data['anomalies']
    
    if not anomalies:
        print("No anomalies found to analyze.")
        return
        
    plt.figure(figsize=(10, 6))
    
    mask = (x >= -1.5) & (x <= 1.5)
    
    for idx, a in enumerate(anomalies):
        V_profile = np.array(a['V_profile'])
        V_core = V_profile[mask]
        
        # Calculate Fourier Transform
        fft_vals = np.abs(np.fft.rfft(V_core))
        fft_freqs = np.fft.rfftfreq(len(V_core), d=(x[1]-x[0]))
        
        # Plot normalized spectrum
        plt.plot(fft_freqs[1:], fft_vals[1:] / np.max(fft_vals[1:]), label=f'Anomaly {a["index"]} (T={a["transmission"]*100:.1f}%)')

    plt.title('Fourier Spectra of All 5 Anomalies')
    plt.xlabel('Spatial Frequency')
    plt.ylabel('Normalized Amplitude')
    plt.xlim(0, 5) # Focus on lower frequencies
    plt.legend()
    plt.grid(True, alpha=0.3)
    
    os.makedirs('paper/figures', exist_ok=True)
    plot_path = 'paper/figures/anomaly_comparison.png'
    plt.savefig(plot_path, dpi=300)
    print(f"[*] Comparison Plot saved to {plot_path}")
    
if __name__ == "__main__":
    analyze_all_anomalies()
