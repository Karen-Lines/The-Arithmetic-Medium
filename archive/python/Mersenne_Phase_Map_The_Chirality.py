"""
mersenne_phase_map.py

Generates the phase map of the Mersenne depth function.
This is the discrete analogue of the BSD phase map.

The x-axis is the exponent p.
The y-axis is the depth ST(M_p).
The color is the chirality p mod 4 (the 1/3/1/3 rotation).

Author: Karen Lines, with the Z3 Lean Assistant
Date: 29 November 2026
"""

import numpy as np
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d import Axes3D

# --- The confirmed Mersenne data (n=1 to n=36) ---

mersenne_exponents = [
    2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203,
    2281, 3217, 4253, 4423, 9689, 9941, 11213, 19937, 21701, 23209, 44497,
    86243, 110503, 132049, 216091, 756839, 859433, 1257787, 1398269, 2976221
]

mersenne_depths = [
    7, 16, 106, 46, 158, 224, 177, 450, 860, 1454, 1441, 1660, 6769, 8494,
    17094, 29821, 30734, 43478, 55906, 60716, 129608, 134345, 153505, 265860,
    293161, 312164, 598067, 1158876, 1482529, 1771117, 2906179, 10197081,
    11568589, 16927967, 18807193, 40055567
]

# --- The phase (the chirality) ---

def chirality(p):
    """The chirality of the Mersenne exponent p mod 4."""
    return p % 4

# --- The 2D Plot ---

def plot_mersenne_phase_2d():
    """Plots the 2D phase map of the Mersenne anchors."""
    fig, ax = plt.subplots(figsize=(12, 8))
    
    # The color is the chirality
    colors = [chirality(p) for p in mersenne_exponents]
    
    # The scatter plot
    scatter = ax.scatter(mersenne_exponents, mersenne_depths, c=colors, cmap='autumn', s=100, edgecolors='black')
    
    ax.set_xlabel('Mersenne exponent p', fontsize=14)
    ax.set_ylabel('Depth ST(M_p)', fontsize=14)
    ax.set_title('Mersenne Phase Map: The Chirality', fontsize=16, fontweight='bold')
    plt.colorbar(scatter, ax=ax, label='Chirality (p mod 4)')
    
    # Log scale for x-axis
    ax.set_xscale('log')
    ax.set_yscale('log')
    
    plt.savefig('mersenne_phase_map_2d.png', dpi=150)
    plt.show()

# --- The 3D Plot ---

def plot_mersenne_phase_3d():
    """Plots the 3D phase surface of the Mersenne anchors."""
    fig = plt.figure(figsize=(12, 8))
    ax = fig.add_subplot(111, projection='3d')
    
    # The x-axis is the exponent
    x = mersenne_exponents
    # The y-axis is the depth
    y = mersenne_depths
    # The z-axis is the chirality
    z = [chirality(p) for p in mersenne_exponents]
    
    ax.scatter(x, y, z, c=z, cmap='autumn', s=100)
    
    ax.set_xlabel('Exponent p', fontsize=12)
    ax.set_ylabel('Depth ST(M_p)', fontsize=12)
    ax.set_zlabel('Chirality (p mod 4)', fontsize=12)
    ax.set_title('3D Mersenne Phase Map: The Discrete Winding', fontsize=16, fontweight='bold')
    
    # Log scale
    ax.set_xscale('log')
    ax.set_yscale('log')
    
    plt.savefig('mersenne_phase_map_3d.png', dpi=150)
    plt.show()

# --- Main ---

if __name__ == "__main__":
    print("Generating the Mersenne phase map (2D)...")
    plot_mersenne_phase_2d()
    print("Generating the Mersenne phase map (3D)...")
    plot_mersenne_phase_3d()
    print("Phase map complete.")
