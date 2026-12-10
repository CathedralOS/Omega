# Reuse a dependency under its declared name

The application registers the same directory twice. Its first registration uses
the explicit alias `local_name`. Its second registration uses the package’s
declared name `declared_name`, which differs from the directory name `shared`.
Both imports call the same implementation and the program exits successfully.

[Dependency declarations and alias scope](../../../../wiki/spec/build/declarations.md)
