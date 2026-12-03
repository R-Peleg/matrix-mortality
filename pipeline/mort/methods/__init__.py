"""One module per decision method.  Each exposes

    run(prob: Problem, orbit: Orbit, **opts) -> dict | None

returning a result record (status, method, and a word or certificate) or None when
the method does not apply.  `mort.classify` tries them in a fixed order.

  mortal   : orbit_bfs (word from the forward BFS), mitm (bidirectional search)
  immortal : all_invertible, lines, colines, arcs, modn

Cone-type certificates are a disjunction of "pieces", each a conjunction of linear
atoms  cx*x + cy*y  REL  0  with REL in {>=, >, =, !=}.
"""
