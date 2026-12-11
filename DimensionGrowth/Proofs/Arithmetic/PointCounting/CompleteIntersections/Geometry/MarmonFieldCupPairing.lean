/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveOpenTrace
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticPointGenerator
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveOpenTrace
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticPointGenerator
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LevelPoincareDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule

/-! Use the same field-wide point class for weak Lefschetz, primitivity
on the proper fibre, and the finite Poincaré pairing. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.Frobenius
namespace DimensionGrowth.Marmon
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]

theorem OpenBinaryDualityInputs.pointClass (inputs : OpenBinaryDualityInputs K) :
    ArithmeticPointClassField K 2 := inputs.2

variable {k : Type} [Field k] [Fintype k] [Algebra k K] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
    [IsProper f] (d p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q)
local notation "Y" => fieldBaseChange (Over.mk f) K
local notation "L" a:arg => constantModuleSheaf (ZMod (2^(a+1))) (Scheme.smallEtaleTopology (Y))

/-- Every smooth connected proper geometric fibre with a rational point
has the equivariant cup law as soon as the geometric top group is cyclic
at every precision and the two field-wide binary duality inputs hold. -/
theorem arithmeticCup_of_binaryInputs [NeZero (2 : K)]
    [SmoothOfRelativeDimension d (pullback.snd (Over.mk f).hom (specAlgebraMap k K))]
    [ConnectedSpace (Y)] (inputs : OpenBinaryDualityInputs K)
    (pt : ∃ s : Spec (.of k) ⟶ X, s ≫ f = 𝟙 _)
    (cyclic : ∀ a : ℕ, Nonempty (Ext (L a) (L a) (2*d) ≃+ ZMod (2^(a+1)))) :
    ∀ a : ℕ, ∃ tr : Ext (L a) (L a) (2*d) →+ ZMod (2^(a+1)),
      Ext.IsDualityPerfect (L a) (L a) (2*d) tr (L a) ∧
      ∀ z, constantExtRestriction (ZMod (2^(a+1)))
        (geometricFrobeniusBaseChange (Over.mk f) K p q card) (2*d) z = (Fintype.card k)^d • z := by
  let g := pullback.snd (Over.mk f).hom (specAlgebraMap k K)
  have : IsProper g := inferInstanceAs (IsProper (pullback.snd f (specAlgebraMap k K)))
  have unit : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (NeZero.ne _)
  have gen := arithmeticPointGenerator_of_field f K 2 d unit inputs.pointClass
  have act := topRestriction_of_pointGenerator f K 2 d p q card unit pt cyclic gen
  intro a
  let tr := (cyclic a).some
  refine ⟨tr.toAddMonoidHom, ?_, by simpa only [← card] using act a⟩
  apply isDualityPerfect_levelPow_of_isFiniteTypeLocallyConstant 2 unit (fun _ _ ↦ inputs.1)
    inputs.2 g d cyclic a tr.toAddMonoidHom tr.injective
  exact Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ _
    (by rw [ModuleCat.isFG_iff]; exact Module.Finite.of_finite)

end DimensionGrowth.Marmon
