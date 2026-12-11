/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyTower
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientAnnihilator
public import Mathlib.RingTheory.Ideal.Quotient.Index

/-! Finite underlying modules at each precision of an integral monodromy
tower, using its actual annihilator and finite residue ring. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance 2100] IrreducibleSpace.connectedSpace

private theorem finite_of_nsmul_zero (R : Type) [CommRing R] (n : ℕ)
    [Finite (R ⧸ Ideal.span ({(n:R)} : Set R))]
    (M : ModuleCat.{1} R) [Module.Finite R M] (kill : n • 𝟙 M = 0) : Finite M := by
  let I := Ideal.span ({(n:R)} : Set R)
  let N := I • (⊤ : Submodule R M)
  have eq : N = ⊥ := by
    apply bot_unique
    intro m hm
    rw [show N = Ideal.span ({(n:R)} : Set R) • (⊤ : Submodule R M) from rfl,
      Submodule.ideal_span_singleton_smul] at hm
    obtain ⟨v,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
    rw [Submodule.mem_bot, Nat.cast_smul_eq_nsmul]
    exact ConcreteCategory.congr_hom kill v
  have : Finite (M ⧸ N) := Submodule.finite_quotient_smul I Module.Finite.fg_top
  exact Finite.of_injective N.mkQ (LinearMap.ker_eq_bot.mp (N.ker_mkQ.trans eq))

variable {R : Type} [CommRing R] {X : Scheme.{0}} [IrreducibleSpace X]
    (hX : IsGeometricallyUnibranch X) (x : GeometricPoint X)
    (F : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{1} R))
local instance (V : X.Etale) : HasSheafify (X.smallEtaleTopology.over V) (ModuleCat.{1} R) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} X.smallEtaleTopology R V

include hX in
/-- If a locally constant level has exponent dividing `n` and the order
modulo `n` is finite, its arithmetic monodromy module is a finite set. -/
theorem arithmeticMonodromyTower_finitePrecision (m : ℕᵒᵖ)
    (lc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant R X.smallEtaleTopology (F.obj m))
    (n : ℕ) [Finite (R ⧸ Ideal.span ({(n:R)} : Set R))] (kill : n • 𝟙 (F.obj m) = 0) :
    Finite ((arithmeticMonodromyTower x F).V.obj m) := by
  obtain ⟨A,M,fg,⟨e⟩⟩ := trivializedByPointedGaloisCovers hX x R (F.obj m) lc
  have : Module.Finite R M := fg
  let V := (PointedGaloisCover.toEtale x).obj A
  let ev := sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} R) ⋙
    (evaluation X.Etaleᵒᵖ (ModuleCat.{1} R)).obj (op V)
  have : Module.Finite R (ev.obj (F.obj m)) := Module.Finite.equiv (e.sectionsEquiv hX)
  have : Finite (ev.obj (F.obj m)) := finite_of_nsmul_zero R n _
    (EtaleCompactSections.coefficientAnnihilator_map ev kill)
  have : Finite ((F.obj m).obj.obj (op ((PointedGaloisCover.toEtale x).obj A))) :=
    inferInstanceAs (Finite (ev.obj (F.obj m)))
  exact Finite.of_surjective (e.monodromyEquiv hX)
    (show Function.Surjective (fun v : ev.obj (F.obj m) ↦ e.monodromyEquiv hX v) from (e.monodromyEquiv hX).surjective)

end DimensionGrowth.Deligne
