import math
import cmath
import time

def linspace(start, stop, num):
    if num == 1: return [start]
    return [start + i * (stop - start) / (num - 1) for i in range(num)]

def tridiagonal_solve_complex(lower, main, upper, rhs):
    """
    Thomas algorithm for complex tridiagonal systems.
    Solves A * x = rhs
    """
    n = len(rhs)
    c_prime = [0j] * n
    d_prime = [0j] * n

    # Forward sweep
    c_prime[0] = upper[0] / main[0]
    d_prime[0] = rhs[0] / main[0]

    for i in range(1, n):
        m = main[i] - lower[i-1] * c_prime[i-1]
        if i < n - 1:
            c_prime[i] = upper[i] / m
        d_prime[i] = (rhs[i] - lower[i-1] * d_prime[i-1]) / m

    # Back substitution
    x = [0j] * n
    x[-1] = d_prime[-1]
    for i in range(n - 2, -1, -1):
        x[i] = d_prime[i] - c_prime[i] * x[i+1]

    return x

def ascii_plot_wave(x, psi, V, width=70, height=12):
    """Plots the probability density |psi|^2 and the potential V."""
    prob = [abs(p)**2 for p in psi]
    
    p_max = max(prob) if max(prob) > 1e-10 else 1.0
    v_max = max(V) if max(V) > 1e-10 else 1.0
    
    canvas = [[' '] * width for _ in range(height)]
    
    # Draw potential (scaled to bottom half)
    for i, xi in enumerate(x):
        col = int(i / len(x) * (width - 1))
        col = max(0, min(width - 1, col))
        v_h = int((V[i] / v_max) * (height // 2))
        if v_h > 0:
            row = height - 1 - v_h
            row = max(0, min(height - 1, row))
            canvas[row][col] = '▒'
            
    # Draw probability density
    for i, xi in enumerate(x):
        col = int(i / len(x) * (width - 1))
        col = max(0, min(width - 1, col))
        p_h = int((prob[i] / p_max) * (height - 1))
        row = height - 1 - p_h
        row = max(0, min(height - 1, row))
        if canvas[row][col] == ' ':
            canvas[row][col] = '█'
        else:
            canvas[row][col] = '▓'

    print(f"\n  {'─' * width}")
    for row in canvas:
        print(f"  {''.join(row)}")
    print(f"  {'─' * width}")

if __name__ == "__main__":
    print("\n" + "=" * 66)
    print("  DAY 6: TIME-DEPENDENT WAVE PACKET DYNAMICS (CRANK-NICOLSON)")
    print("=" * 66)
    
    # Parameters
    N = 300
    L = 30.0
    x = linspace(-L/2, L/2, N)
    dx = x[1] - x[0]
    dt = 0.05
    
    # Potential: A rectangular barrier in the middle
    V = [0.0] * N
    V0 = 1.5
    barrier_width = 2.0
    for i in range(N):
        if -barrier_width/2 <= x[i] <= barrier_width/2:
            V[i] = V0
            
    # Initial Wave Packet (Gaussian moving to the right)
    x0 = -8.0
    sigma = 1.5
    k0 = 2.0  # Initial momentum (Energy E = k0^2 / 2 = 2.0, so E > V0)
    
    psi = []
    # Normalization constant (approximate for display)
    norm = 1.0 / math.sqrt(sigma * math.sqrt(2 * math.pi))
    for xi in x:
        envelope = math.exp(-(xi - x0)**2 / (4 * sigma**2))
        phase = cmath.exp(1j * k0 * xi)
        psi.append(norm * envelope * phase)
        
    # Crank-Nicolson Matrices
    # A = I + i(dt/2)H
    # B = I - i(dt/2)H
    # H * psi = - (1 / 2dx^2) (psi_{i-1} - 2psi_i + psi_{i+1}) + V_i psi_i
    
    r = 1j * dt / (4 * dx**2)
    
    lower_A = [-r] * (N - 1)
    upper_A = [-r] * (N - 1)
    main_A = [1.0 + 1j * dt/2 * (V[i] + 1.0/dx**2) for i in range(N)]
    
    lower_B = [r] * (N - 1)
    upper_B = [r] * (N - 1)
    main_B = [1.0 - 1j * dt/2 * (V[i] + 1.0/dx**2) for i in range(N)]
    
    print("Simulation starting... Wave packet initialized at x = -8.0, moving right.")
    
    # Time loop
    steps = 150
    plot_every = 30
    
    for step in range(steps + 1):
        if step % plot_every == 0:
            print(f"\nTime t = {step * dt:.2f}")
            ascii_plot_wave(x, psi, V)
            time.sleep(0.5)
            
        # Calculate rhs = B * psi
        rhs = [0j] * N
        rhs[0] = main_B[0] * psi[0] + upper_B[0] * psi[1]
        for i in range(1, N - 1):
            rhs[i] = lower_B[i-1] * psi[i-1] + main_B[i] * psi[i] + upper_B[i] * psi[i+1]
        rhs[-1] = lower_B[-1] * psi[-2] + main_B[-1] * psi[-1]
        
        # Solve A * psi_new = rhs
        psi = tridiagonal_solve_complex(lower_A, main_A, upper_A, rhs)
        
    print("\n[!] Simulation complete. Wave packet has collided with the barrier.")
    print("Notice how part of the wave reflected, and part transmitted (tunneled) through!")
