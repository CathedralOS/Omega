# Survey footprint and map window

Run `omega run samples/programs/scientific/computational_geometry_mesh/build.omg` from the repository root. No input is needed. Exit 1 signals a failed check.

The twelve survey observations include a repeated pivot, two coincident interior points and points on hull edges. The Graham scan selects successive polar angles from a borrowed slice in quadratic time. It orders equal angles by increasing distance and pops non-left turns. The footprint retains only the four corners of the diamond centered at (7,7) with radius 7.

Sutherland–Hodgman clips that footprint against the four sides of the closed square [2,12]². Each corner loses a triangle of height 2 and base 4. The resulting octagon has area 82. The sample checks every vertex in traversal order. A disjoint window must give an empty polygon. An intersection between lattice points must return failure, since rounding it would change later cuts.

The point-region quadtree indexes up to 16 observations in [0,16)². Each of four quadrants contains four leaves. Split lines belong to the eastern or northern child. Queries skip disjoint quadrants and leaves and follow indices into the original survey for partial overlaps. The five closed windows cover the whole map, [4,8]², the repeated center, the root split point and an empty corner. Each count must match both the expected value and a direct scan.

The integer predicates assume coordinates in [−10⁹,10⁹]. Products and sums fit signed 64 bits on this domain. Two nearly parallel rays have products near 10¹⁸ differing by one. The program checks both orders and exact collinearity. Polygon buffers allow 16 hull vertices plus one new vertex per clipping plane.
