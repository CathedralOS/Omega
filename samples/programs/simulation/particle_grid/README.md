# Particle grid

Eight particles move on a four-by-four torus. Each cell spans 64 subcells.
The low six bits of each coordinate locate a particle inside its cell.
Position and velocity live in separate horizontal and vertical arrays indexed
by entity. Their domains distinguish coordinates from speeds.

Each tick consumes one slot of a repeating four-event ring. Bits 0–2 select
the entity, bit 3 selects the vertical axis and bits 4–7 encode the impulse.
The velocity increment saturates. A particle starting in heat of at least
192 then loses one unit of speed on each axis, down to zero. Positions wrap
after 256 subcells.

The next heat grid starts with one quarter of each cell's old heat plus one
quarter of its western neighbor's heat, rounding each term down. Each arrival
adds 144, capped at 255. Keeping the old grid readable for the entire tick
prevents an early arrival from changing another particle's drag.

## Reproduce

From this directory run the following commands.

```sh
omega run build.omg
omega build --compare-tests --target linux_x86_64 build.omg
```

Starting at 17, multiply the checksum by 31 and add each byte modulo 2³².
For every tick, visit columns, rows, east speeds and south speeds in entity
order, then heat in row order. The test checks the second event's encoding
(`7b`) and three cumulative checksums.

| Ticks | Checksum |
| ---: | --- |
| 1 | `105944a0` |
| 4 | `5c3d74bc` |
| 32 | `bcf7628c` |

The application and the registered test print the final checksum in lowercase
hexadecimal followed by a newline.
