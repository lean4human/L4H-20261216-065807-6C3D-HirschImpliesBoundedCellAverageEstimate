# Hirsch bound and the mean diameter of bounded cells

## Original statement

For $d\ge1$ and $n\ge d+1$, if the Hirsch bound holds for all bounded full-dimensional polytopes in dimension $d$, then the greatest mean diameter satisfies $\Delta(d,n)\le d+2d/(n-1)$.

## Source or original work

Antoine Deza, Tamás Terlaky and Yuriy Zinchenko prove the conditional estimate in Proposition 3.1 by counting facets of bounded cells.

## Definitions and assumptions

In real affine space take nonzero normals. Every choice of $d$ hyperplanes meets at a unique point and no $d+1$ meet. Count closures of bounded components of the complement. Cell diameter counts edges on a shortest path, maximized over pairs of vertices. Give all bounded cells equal weight. Maximize over all such arrangements with the given plane count and dimension. The Hirsch hypothesis bounds the graph diameter of every bounded full-dimensional intersection of $m$ halfspaces by $m-d$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Average diameter of a bounded cell of a simple arrangement

https://web.archive.org/web/20250119044246id_/http://www.openproblemgarden.org/op/average_diameter_of_a_bounded_cell_of_a_simple_arrangement

File SHA-256: 72553b489dae6bf60f4d195cde82d6c282901f572de1059341e166df2a0b92ea

Open Problem Garden, node 605, Discussion, conditional upper bound

If the conjecture of Hirsch holds, then $ \Delta_{\mathcal{A}}(d,n)\leq d+\frac{2d}{n-1} $.
