/*
We represent typed call signatures and dispatch families (`calls`), executable
machines, states, and statement control graphs (`control_flow`), and typed
symbol/identity names (`names`) in `TypedTrees`.
*/

pub mod calls;

pub mod control_flow;

pub mod names;
