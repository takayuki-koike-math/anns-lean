# Sources for Ueda theory

The two entries use 164 proof modules from the ANNS development.
The 554 supporting modules in `UedaTypeLinearization/` come from Takayuki Koike's
[Lean supplement on singular curves](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/93f9337745c16a3e8a3b735a3163d0e5160443fc/LeanProjects/UedaTypeLinearization),
commit `93f9337745c16a3e8a3b735a3163d0e5160443fc`, under the
[Apache License 2.0](../ThirdPartyLicenses/UedaTypeLinearization-Apache-2.0.txt).
We include only the transitive dependencies of the two entry modules.
[`Theorem38Batch.lean`](../UedaTypeLinearization/Theorem38Batch.lean) uses the copy of
Siegel's majorant theorem in Chapter II and updates the accompanying comment.
The other supporting modules have the same content. We normalized line endings to LF in 72 files. Compare the [source hashes](ueda-sources.json).
This keeps one copy of the declarations and avoids a circular Lake dependency.

Use `import ANNS.Ueda` with this version of ANNS.
Do not add a second copy of the standalone package to the same Lake project.
See the [theorem guide](UEDA.md) for the geometric hypotheses and conclusions.
