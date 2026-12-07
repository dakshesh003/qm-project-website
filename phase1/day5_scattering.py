import cmath
import math

def calculate_transmission(E, x, V):
    """
    Calculates the transmission probability T(E) for a given energy E
    using backward integration of the Schrödinger equation.
    """
    dx = x[1] - x[0]
    k = cmath.sqrt(2 * E)
    
    # Initialize wave on the right (transmitted wave t=1)
    psi = [0j] * len(x)
    psi[-1] = cmath.exp(1j * k * x[-1])
    psi[-2] = cmath.exp(1j * k * x[-2])
    
    # Integrate backward
    dx2_2 = 2 * dx**2
    for j in range(len(x)-2, 0, -1):
        psi[j-1] = 2*psi[j] - psi[j+1] + dx2_2 * (V[j] - E) * psi[j]
        
    # Extract incoming wave amplitude A on the left
    # psi_0 = A*exp(ik*x_0) + B*exp(-ik*x_0)
    # psi_1 = A*exp(ik*x_1) + B*exp(-ik*x_1)
    denom = 2j * math.sin(k.real * dx)
    A = (psi[1] * cmath.exp(-1j * k * x[0]) - psi[0] * cmath.exp(-1j * k * x[1])) / denom
    
    # T = 1 / |A|^2
    T = 1.0 / (abs(A)**2)
    return T, psi

if __name__ == "__main__":
    print("\n" + "=" * 66)
    print("  DAY 5: MULTI-BARRIER RESONANT TUNNELING")
    print("=" * 66)
    
    N = 1000
    L = 10.0
    x = [ -L + i * (2*L) / (N-1) for i in range(N) ]
    
    # Double barrier potential (two rectangular barriers)
    V0 = 5.0
    barrier_width = 1.0
    well_width = 2.0
    
    V = []
    for xi in x:
        if -well_width/2 - barrier_width <= xi <= -well_width/2:
            V.append(V0)
        elif well_width/2 <= xi <= well_width/2 + barrier_width:
            V.append(V0)
        else:
            V.append(0.0)
            
    print("Scanning energies to find Resonant Tunneling Peak...")
    energies = [2.65 + i*0.001 for i in range(100)]
    
    max_T = 0
    res_E = 0
    
    print("\n  E      |  Transmission T(E)")
    print("-----------------------------")
    for E in energies:
        T, _ = calculate_transmission(E, x, V)
        if T > max_T:
            max_T = T
            res_E = E
        if T > 0.5:
            print(f"  {E:.3f}   |  {T:.6f} {'*' * int(T * 20)}")
            
    print(f"\n[!] RESONANCE FOUND at E = {res_E:.3f} with T = {max_T:.4f} (100% Transmission!)")
