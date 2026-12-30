import RiemannZeta

/-!
# Release linter gate

Batteries selects declarations by module prefix. The import-only root has
no declarations of its own. Run the full default set on every prefix in
the foundation's import graph. The verifier checks the reported coverage.
-/

#lint in GuthMaynard
#lint in GuthMaynardExternal
#lint in HardyZ
#lint in Nonvanishing
#lint in CompletedZetaSymmetry
#lint in FiniteDirichletPolynomial
#lint in CrossNormProduct
#lint in PublicationContract
