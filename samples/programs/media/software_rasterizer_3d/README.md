# Software rasterizer

Run `./target/release/xtask sample-gate --filter samples/programs/media/software_rasterizer_3d --no-cache` from the repository root.

Two smooth-shaded triangles intersect in an 8×8 framebuffer. The sample uses
a bottom-left origin, pixel centres, counterclockwise winding and a strict
less-than depth test. Both triangles fit inside the frustum and share no
edges, so the sample needs neither clipping nor a shared-edge tie breaker.

## Checking the image

The blue triangle projects to (1,1), (7,1), (3,7) at eye distances 2, 4, 2.
The red triangle projects to (1,2), (7,2), (5,7) at distance 2.5.
The reference arrays in `main.omg` come from solving for screen weights
directly in double precision. For each sample centre, divide its height
above the base by the triangle height to get the top weight. Subtract the
top vertex's weighted horizontal offset from the distance to the left
vertex and divide by the base width to get the right weight. The left
weight is the remainder.

Blue covers 19 pixels and red covers 15. Of the ten in common, blue wins
seven and red wins three. The stored depth is 1.25 times the difference between one and the
weighted reciprocal eye distance, rounded to four decimals in the
reference. The tolerance of 0.000051 allows half a decimal step plus
binary32 roundoff.

For the winning triangle, weight each vertex normal by its screen weight
divided by eye distance, then normalize the sum. The reference adds 15
ambient units, up to 150 diffuse units and up to 85 Blinn–Phong specular
units with exponent eight. Truncate to an integer and put it in the red
or blue byte of 0xRRGGBB. Both submission orders must reproduce every
color exactly and every depth within tolerance, including the clear cells.
