/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonAmbientTopAction
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonFieldCupPairing

/-! Finite weak Lefschetz, the top class and the middle weight on the
actual arithmetic complete-intersection fibre. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.Frobenius Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.Marmon
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {n r b : ℕ} {k : Type} [Field k] [Fintype k] [NeZero (2 : Alg k)]
    (ds : Fin r → Fin (b+1)) (fs : Fin r → Poly k n) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "π" => projectiveProjection k fs (fun i ↦ (ds i).val) hom
local notation "Y" => fieldBaseChange (Over.mk (π)) (Alg k)
local notation "U_" a:arg => constantModuleSheaf (ZMod (2^(a+1))) (Scheme.smallEtaleTopology (Y))
variable [GeometricallyIntegral (projectiveProjection k fs (fun i ↦ (ds i).val) hom)] (inputs : OpenBinaryDualityInputs (Alg k))

include inputs

/-- The finite lower Tate law for every geometrically integral positive-degree
complete intersection of the expected dimension and positive codimension. -/
theorem projectiveFiniteTate_of_binaryInputs (room : r < n) (codim : 0 < r)
    (pos : ∀ j, 0 < (ds j).val) (dim : affineDim (locus (fun j ↦ geometric (fs j))) = ↑(n-r))
    (p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q) :
    projectiveFiniteTate ds fs hom p q card := by
  cases r with
  | zero => omega
  | succ r =>
    cases n with
    | zero => omega
    | succ n =>
      exact projectiveFiniteTate_of_ambient inputs ds fs hom pos (by simpa using dim) p q card
        (ambientFiniteTate_of_fieldPointClass n p q card inputs.pointClass)

/-- On the same smooth arithmetic fibre, cyclicity of its top group,
the field-wide duality inputs and its middle weight give all cup laws. -/
theorem projectiveCupLaws_of_binaryInputs
    [SmoothOfRelativeDimension (n-r-1) (π)] (room : r < n) (codim : 0 < r)
    (pos : ∀ j, 0 < (ds j).val) (dim : affineDim (locus (fun j ↦ geometric (fs j))) = ↑(n-r))
    (pt : Nonempty (EtaleSections (π))) (p q : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^q) (perfect : projectiveConstantLevelsPerfect ds fs hom) (ι : ℚ_[2] →+* ℂ)
    (cyclic : ∀ a : ℕ, Nonempty (Ext (U_ a) (U_ a) (2*(n-r-1)) ≃+ ZMod (2^(a+1))))
    (weight : projectiveMiddleWeight ds fs hom p q card perfect ι) :
    projectiveCupLaws ds fs hom p q card perfect ι := by
  let g := pullback.snd (π) (specAlgebraMap k (Alg k))
  have : IsIntegral (Y) := GeometricallyIntegral.isIntegral_of_subsingleton g
  have : SmoothOfRelativeDimension (n-r-1) (pullback.snd (Over.mk (π)).hom (specAlgebraMap k (Alg k))) :=
    inferInstanceAs (SmoothOfRelativeDimension (n-r-1) g)
  exact ⟨projectiveLowerTate_of_finite ds fs hom p q card perfect
    (projectiveFiniteTate_of_binaryInputs ds fs hom inputs room codim pos dim p q card),
    arithmeticCup_of_binaryInputs (π) (n-r-1) p q card inputs ⟨pt.some.val,pt.some.property⟩ cyclic, weight⟩

end DimensionGrowth.Marmon
