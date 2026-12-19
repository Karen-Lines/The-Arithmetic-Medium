import numpy as np
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d import Axes3D
import mpmath as mp

mp.dps = 30

# The a_p coefficients for the curve 37a1 (Y^2 + Y = X^3 + X^2 - 2X)
# Source: LMFDB
a_p = {
    2: -2, 3: -3, 5: -2, 7: -1, 11: -5, 13: -2, 17: -6,
    19: 6, 23: -4, 29: 4, 31: -9, 37: -1, 41: 6, 43: 10,
    47: 6, 53: 6, 59: 6, 61: -13, 67: -2, 71: -6, 73: 6,
    79: 4, 83: 14, 89: 4, 97: 2
}

def L_E(s):
    """The L-function of the curve 37a1, via Euler product."""
    result = mp.mpf(1)
    for p, ap in a_p.items():
        # Local factor: (1 - ap * p^(-s) + p^(1-2s))^(-1)
        local = 1 - ap * mp.power(p, -s) + mp.power(p, 1 - 2*s)
        result *= 1 / local
    return result

def completed_L(s):
    """The completed L-function: Lambda(s) = N^(s/2) * (2pi)^(-s) * Gamma(s) * L(E, s)."""
    N = 37
    return mp.power(N, s/2) * mp.power(2 * mp.pi, -s) * mp.gamma(s) * L_E(s)

def generate_phase_map():
    sigma = np.linspace(0.1, 1.9, 100)
    t = np.linspace(-15, 15, 100)
    S, T = np.meshgrid(sigma, t)
    Z = S + 1j * T
    
    phase = np.zeros_like(Z, dtype=float)
    magnitude = np.zeros_like(Z, dtype=float)
    for i in range(Z.shape[0]):
        for j in range(Z.shape[1]):
            s = Z[i, j]
            # Avoid the pole at s=1
            if abs(s - 1) < 0.05:
                phase[i, j] = 0.0  # Placeholder at the pole
                magnitude[i, j] = 1e10  # Huge magnitude at the pole
            else:
                lam = completed_L(s)
                phase[i, j] = np.angle(complex(lam))
                magnitude[i, j] = abs(complex(lam))
    
    # --- 2D Plot ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(14, 6))
    
    im1 = ax1.imshow(phase, extent=[0.1, 1.9, -15, 15], origin='lower', cmap='twilight', aspect='auto')
    ax1.axvline(1, color='red', linewidth=2, label='Critical Line (s=1)')
    ax1.set_xlabel('Re(s) = σ')
    ax1.set_ylabel('Im(s) = t')
    ax1.set_title('2D Phase Map (BSD)')
    plt.colorbar(im1, ax=ax1, label='Phase')
    
    im2 = ax2.imshow(np.log10(magnitude + 1e-10), extent=[0.1, 1.9, -15, 15], origin='lower', cmap='viridis', aspect='auto')
    ax2.axvline(1, color='red', linewidth=2, label='Critical Line (s=1)')
    ax2.set_xlabel('Re(s) = σ')
    ax2.set_ylabel('Im(s) = t')
    ax2.set_title('2D Magnitude (BSD)')
    plt.colorbar(im2, ax=ax2, label='log10 |L(E,s)|')
    
    plt.tight_layout()
    plt.savefig('bsd_phase_map_2d.png', dpi=150)
    plt.show()
    
    # --- 3D Plot ---
    fig = plt.figure(figsize=(10, 8))
    ax = fig.add_subplot(111, projection='3d')
    surf = ax.plot_surface(S, T, phase, cmap='twilight', edgecolor='none')
    ax.set_xlabel('Re(s) = σ')
    ax.set_ylabel('Im(s) = t')
    ax.set_zlabel('Phase')
    ax.set_title('3D BSD Phase Map')
    plt.savefig('bsd_phase_map_3d.png', dpi=150)
    plt.show()

if __name__ == "__main__":
    print("Generating the BSD phase map...")
    generate_phase_map()
    print("Phase map complete. Saved as bsd_phase_map_2d.png and bsd_phase_map_3d.png.")
