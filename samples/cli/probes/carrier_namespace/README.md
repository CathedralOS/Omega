# Module machine with an explicit borrow

The reward module exports a machine that adds one gold piece through a mutable borrow. The caller passes its reward field to that machine and its eight-byte array to a local machine that reads the length. Both results select the success arm.
