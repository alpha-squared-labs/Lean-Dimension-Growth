/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactDegreeZero
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Sites.Limits

/-! Change of coefficients for compactly supported étale cohomology on a fixed
compactification. The transition on the Artin–Schreier tower is induced by the
coefficient homomorphism on the character sheaves. In degree zero the inverse
limit of the geometric finite-level cohomology groups vanishes. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace DimensionGrowth.EtaleCompactSections

variable {X S : Scheme.{0}} (j : X ⟶ S) [IsOpenImmersion j]

/-- The underlying abelian sheaf of the extension by zero. -/
abbrev compactAbelianSheaf {R : Type} [Ring R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :=
  (sheafCompose S.smallEtaleTopology (forget₂ (ModuleCat R) AddCommGrpCat.{0})).obj
    ((extensionByZero j R).obj F)

/-- Compactly supported cohomology with a chosen compactification. -/
abbrev compactCohomology {R : Type} [Ring R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (i : ℕ) :=
  Sheaf.H.{0} (compactAbelianSheaf j F) i

variable {R T : Type} [CommRing R] [CommRing T] (h : R →+* T)
  {F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)} {G : Sheaf X.smallEtaleTopology (ModuleCat.{0} T)}
  (φ : F ⟶ (sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj G)

/-- Extend a semilinear map across the boundary by the `j_! ⊣ j^*`
adjunction. Its restriction to the interior is the given coefficient change. -/
def extendCoefficientMap : (extensionByZero j R).obj F ⟶
    (sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj ((extensionByZero j T).obj G) :=
  ((extensionByZeroAdjunction j).homEquiv F _).symm
    (φ ≫ (sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).map
      ((extensionByZeroAdjunction j).unit.app G))

/-- The underlying additive map between the extensions by zero in different coefficients. -/
def compactAbelianMap : compactAbelianSheaf j F ⟶ compactAbelianSheaf j G :=
  (sheafCompose S.smallEtaleTopology (forget₂ (ModuleCat R) AddCommGrpCat.{0})).map
    (extendCoefficientMap j h φ)

/-- A sheaf inverse limit has zero degree-zero cohomology as soon as the
degree-zero cohomology of each of its terms vanishes. In degree zero this
follows directly from the universal property of the limit and Ext⁰. -/
theorem degreeZero_of_limit {S : Scheme.{0}}
    (D : ℕᵒᵖ ⥤ Sheaf S.smallEtaleTopology AddCommGrpCat.{0})
    (hD : ∀ n, Subsingleton (Sheaf.H.{0} (D.obj n) 0)) : Subsingleton (Sheaf.H.{0} (limit D) 0) := by
  refine ⟨fun x y ↦ CategoryTheory.Abelian.Ext.addEquiv₀.injective (limit.hom_ext fun n ↦ ?_)⟩
  rw [← Sheaf.H.addEquiv₀_map (limit.π D n), ← Sheaf.H.addEquiv₀_map (limit.π D n)]
  exact congrArg _ ((hD n).elim _ _)

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients

variable (k : Type) [Field k] [Fintype k] {K : Type} [Field K] [Algebra k K]
  [NeZero (2 : K)] [NeZero (3 : K)] (m d e : K)
  (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e)))

local notation "t" => parameter m d e
local notation "et" => parameterCover_etale_over k m d e

/-- The inverse system of the extensions by zero of the actual finite levels.
Its arrows come from reduction of the universal character's group ring. -/
def characterCompactSheafTower : ℕᵒᵖ ⥤ Sheaf C.Xbar.smallEtaleTopology AddCommGrpCat.{0} :=
  Functor.ofOpSequence (X := fun n ↦ compactAbelianSheaf C.j (levelSheaf t et n))
    fun n ↦ compactAbelianMap C.j (reduce k (Nat.le_succ n))
      (changeCharacterSheaf (reduce k (Nat.le_succ n)) t et _ _ (change_universal k _))

/-- The inverse system of compactly supported étale cohomology groups,
in any degree, obtained by applying cohomology to these sheaf maps. -/
abbrev characterCompactTower (i : ℕ) : ℕᵒᵖ ⥤ AddCommGrpCat.{0} :=
  characterCompactSheafTower k m d e C ⋙ Sheaf.functorH.{0} C.Xbar.smallEtaleTopology i

/-- The integral inverse limit of `H_c⁰` vanishes. In particular this holds
on the geometric parameter line, with the original finite-field character
in every coefficient reduction. -/
theorem characterCompactLimit_degreeZero : IsZero (limit (characterCompactTower k m d e C 0)) := by
  apply (limit.isLimit _).isZero_pt
  apply (characterCompactTower k m d e C 0).isZero_iff.mpr
  intro n
  have := levelCharacterSheaf_compactDegreeZero k m d e n.unop C
  exact AddCommGrpCat.isZero_of_subsingleton
    (AddCommGrpCat.of (compactCohomology C.j (levelSheaf t et n.unop) 0))

/-- The inverse limit of the extended finite sheaves, on the same
compactification, also has zero H⁰. -/
theorem characterCompactSheafLimit_degreeZero :
    Subsingleton (Sheaf.H.{0} (limit (characterCompactSheafTower k m d e C)) 0) :=
  degreeZero_of_limit _ fun n ↦ levelCharacterSheaf_compactDegreeZero k m d e n.unop C

end DimensionGrowth.FixedSquareEllipticOpen
