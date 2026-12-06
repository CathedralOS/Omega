# Placed linear field take and refill (ownership.md)

Positive takes a linear field, refills it, and disposes both; negative takes the same linear field twice before refill.

The [placed field program](placed_swap/main.omg) takes a linear token through its layout accessor, refills the field, then swaps in a third token. It checks both words of the original, displaced and installed tokens before consuming each one. Its [negative twin](invalid_placed_second_take/main.omg) tries to take the same field again before the refill.
