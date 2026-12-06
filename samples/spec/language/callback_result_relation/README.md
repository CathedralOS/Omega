# Callback result relations

A wrapper may promise the selected callback’s guarantee for the value it returns. [Callback result relations](../../../../wiki/spec/language/effects.md#callback-result-relations)

| Program | What the wrapper does |
| --- | --- |
| [Forward a result](positive/main.omg) | Returns the callback’s result. The caller checks that adding one to 41 produced 42. |
| [Return an unrelated value](invalid_overwrite/main.omg) | Calls the callback, then returns zero. The wrapper cannot prove its guarantee. |
| [Write a neighboring element](disjoint_write/main.omg) | Saves the result of reading the first word, writes the second word, and returns the saved value. The caller checks the returned 7 and the stored 13. |
| [Overwrite the borrowed element](invalid_same_element_write/main.omg) | Changes only the destination of the write. The callback observed the earlier contents of the first word, so its guarantee cannot establish the wrapper’s postcondition. |
| [Forward a borrowed input](borrowed_input/main.omg) | Reads the first of two borrowed words. The caller checks that the result is 4. |
| [Claim the independent borrow](invalid_independent_borrow/main.omg) | Reads the first word but promises the callback’s guarantee for the second. The wrapper fails its postcondition. |
