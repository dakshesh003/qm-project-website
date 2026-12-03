# Quantum Tunneling Through Non-Standard Barrier Geometries

A computational quantum mechanics project by **Dakshesh Das** exploring a simple question:

> **Textbooks almost always teach quantum tunneling using flat, rectangular walls. What changes when barriers have realistic, curved shapes instead?**

---

## The Idea in Plain English

In classical physics, if you throw a ball at a wall without enough energy to go over it, the ball always bounces back. In quantum mechanics, tiny particles like electrons behave like waves, so part of the wave can leak straight through the barrier—a phenomenon called **quantum tunneling**.

Because solving the Schrödinger equation by hand is only easy for flat rectangular walls, introductory courses usually stick to rectangles. Real-world barriers (in atoms, molecules, microchips, and nuclear fusion) are curved, sloped, or rounded.

To test how much that shape assumption matters, I built a **1D Schrödinger equation solver from scratch in pure Python** (no NumPy or SciPy required) and tested five barrier shapes side by side:

- **Rectangular** (flat wall)
- **Parabolic** (rounded hill)
- **Gaussian** (smooth bell curve)
- **Triangular** (linear slope)
- **Exponential** (sharp peak with fast decay)

---

## What the Simulations Found

1. **Shape Changes Tunneling by Millions of Times (at Fixed Height and Width)**
   - Comparing all five barriers at peak height $V_0 = 5.0$, particle energy $E = 1.0$, and width $W = 5.0$, the **Exponential** barrier transmits roughly **$2.3 \times 10^6$ times** more than the flat **Rectangular** baseline ($3.0 \times 10^{-6}$ vs. $1.3 \times 10^{-12}$).
   - Rank order from highest to lowest transmission: `Exponential > Triangular > Gaussian > Parabolic > Rectangular`.

2. **Why It Happens: The Shape Factor ($S$) & Total Barrier Area**
   - Using the WKB approximation, I defined a dimensionless **Shape Factor** $S = \gamma_{\text{shape}} / \gamma_{\text{rect}}$, connecting this behavior to field-emission physics (the Nordheim function and Jensen's shape-factor framework).
   - When all five barriers are scaled to hold the **exact same integrated area** ($A = \int V(x)\,dx = 15.0$), the huge gap shrinks to **$3\times\text{--}5\times$**. That shows the million-fold jump is driven mainly by **how much total barrier area** the particle has to cross, with curvature adding a secondary $3\times\text{--}5\times$ boost.

3. **Verified Against Exact Textbook Math**
   - Checked the pure-Python finite-difference solver against analytical solutions for the **Infinite Square Well** and **Harmonic Oscillator**—all first six energy levels matched to **under 0.04% error**, with textbook $O(\Delta x^2)$ grid convergence.

4. **Extra Quantum Systems Simulated With the Same Engine**
   - **Double-Well Tunnel Splitting:** Symmetric/antisymmetric states and exponential splitting decay.
   - **Morse Potential:** Realistic anharmonic molecular vibrations (compressing energy gaps toward dissociation).
   - **Crystal Lattice & Disorder:** Energy bands and band gaps in periodic wells, plus **Anderson localization** when random disorder is added.
   - **Resonant Tunneling:** Double-barrier interference reaching $T \to 1$ at matching de Broglie wavelengths.
   - **Time-Dependent Wave Packets:** Crank–Nicolson animations showing a wave packet splitting into reflected and transmitted parts at a barrier.

---

## Visual Highlights

| Five Barrier Shapes | Tunneling Across Widths | Wave Packet Splitting |
| :---: | :---: | :---: |
| ![Barrier Profiles](figures/barrier_profiles.png) | ![Shape Factor Scaling](figures/shape_factor.png) | ![Wave Packet Scattering](figures/wavepacket.png) |

---

## Repository Guide

- [`main.pdf`](main.pdf) — Full research paper (*Numerical Investigation of Quantum Tunneling Through Non-Standard Barrier Geometries*)
- [`index.html`](index.html) — Project website & interactive presentation
- [`source_code/verify_pure_python.py`](source_code/verify_pure_python.py) — Dependency-free Python Schrödinger solver (Sturm bisection + inverse iteration)
- [`figures/`](figures/) — Publication plots generated from the simulation data
- [`qm_paper.zip`](qm_paper.zip) — Bundled paper source and figures

---

## Quick Start (Run the Solver Locally)

```bash
python3 source_code/verify_pure_python.py
```

Requires only standard **Python 3**—zero external packages needed.
