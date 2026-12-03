"""Mortality of small sets of 2x2 integer matrices: exact decision procedures.

Modules
-------
linalg     exact 2x2 integer algebra on numpy arrays (int64, object dtype on overflow risk)
symmetry   symmetries preserving mortality; sign classes and canonical forms
orbit      the reduction to RP^1 (`Problem`) and the forward orbit BFS (`Orbit`)
rp1        angles, rational directions and arcs (double cones) on RP^1
methods/   one module per decision method (see `mort.methods`)
classify   runs the methods in order
"""

from .classify import classify
from .orbit import Orbit, Problem

__all__ = ["classify", "Orbit", "Problem"]
