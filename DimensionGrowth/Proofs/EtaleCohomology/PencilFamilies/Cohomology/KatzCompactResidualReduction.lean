/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveCompactificationBound
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! Reduction modulo two in top compactly supported cohomology on a curve.
The residue of a bounded-exponent sheaf is its actual cokernel of two. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Katz
open EtaleCompactSections
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{1}
variable {X : Scheme.{0}}
local notation "A" => Sheaf X.smallEtaleTopology Ab

private theorem topSurjective {d m : ℕ} (bound : FourierAnnihilatorBound X m d)
    {F G : A} (f : F ⟶ G) [Epi f] (ann : m • 𝟙 F = 0) :
    Function.Surjective (Sheaf.H.map.{1} f d) := by
  have annKer : m • 𝟙 (kernel f) = 0 := by
    apply (cancel_mono (kernel.ι f)).mp
    rw [Preadditive.nsmul_comp,Category.id_comp,zero_comp]
    simpa only [Preadditive.comp_nsmul,Category.comp_id,comp_zero] using congrArg (kernel.ι f ≫ ·) ann
  have high := bound (kernel f) annKer (d+1) (Nat.lt_succ_self _)
  exact fun x ↦ Sheaf.H.longSequence_exact₃ (TauCeti.kernelSequence_shortExact f) x rfl (high.elim _ 0)

/-- At the cohomological dimension bound, binary-power coefficients have
zero cohomology exactly when their reduction modulo two does. -/
theorem topCohomology_iff_residue {d a : ℕ} (bound : FourierAnnihilatorBound X (2^a) d)
    (F : A) (ann : 2^a • 𝟙 F = 0) :
    Subsingleton (Sheaf.H.{1} F d) ↔ Subsingleton (Sheaf.H.{1} (cokernel (2 • 𝟙 F)) d) := by
  let t := 2 • 𝟙 F
  constructor
  · intro h
    exact (topSurjective bound (cokernel.π t) ann).subsingleton
  intro residue
  let e := factorThruImage t
  let i := image.ι t
  let H := Sheaf.functorH.{1} X.smallEtaleTopology d
  have : Subsingleton (H.obj (cokernel t)) := residue
  have r : Subsingleton (Sheaf.H.{1} (cokernel i) d) :=
    (H.mapIso (cokernelImageι t)).addCommGroupIsoToAddEquiv.injective.subsingleton
  have si : Function.Surjective (Sheaf.H.map.{1} i d) := fun x ↦
    Sheaf.H.longSequence_exact₂ (TauCeti.cokernelSequence_shortExact i) x (r.elim _ 0)
  have twice : Function.Surjective (fun x : Sheaf.H.{1} F d ↦ 2 • x) := by
    intro x
    obtain ⟨v,hv⟩ := si x
    obtain ⟨u,hu⟩ := topSurjective bound e ann v
    refine ⟨u,?_⟩
    have val : Sheaf.H.map.{1} t d u = x := by
      rw [← image.fac t,Sheaf.H.map_comp_apply,hu,hv]
    simpa only [t,two_nsmul,Sheaf.H.map_add_apply,Sheaf.H.map_id_apply] using val
  have all (n : ℕ) : Function.Surjective (fun x : Sheaf.H.{1} F d ↦ 2^n • x) := by
    induction n with
    | zero => exact fun x ↦ ⟨x,by simp⟩
    | succ n ih =>
      simpa only [pow_succ,mul_smul,Function.comp_def] using ih.comp twice
  have kill := coefficientAnnihilator_map H ann
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨y,rfl⟩ := all a x
  exact congrArg (fun (g : H.obj F ⟶ H.obj F) ↦ g y) kill

/-- On a proper geometric curve compactification the same reduction
criterion holds for the zero extension from any open, without lissity. -/
theorem compactTwo_iff_residue {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    (p : X ⟶ Spec (.of K)) [IsProper p] (dim : topologicalKrullDim X ≤ 1)
    {U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (F : Sheaf U.smallEtaleTopology Ab)
    (a : ℕ) (ann : 2^a • 𝟙 F = 0) :
    let J := Stacks.EtaleCohomology.extensionByZero.{0,0} j
    Subsingleton (Sheaf.H.{1} (J.obj F) 2) ↔
      Subsingleton (Sheaf.H.{1} (J.obj (cokernel (2 • 𝟙 F))) 2) := by
  let J := Stacks.EtaleCohomology.extensionByZero.{0,0} j
  have : J.Additive := inferInstanceAs (Stacks.EtaleCohomology.extensionByZero.{0,0} j).Additive
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  have eq : J.map (2 • 𝟙 F) = 2 • 𝟙 (J.obj F) := by rw [J.map_nsmul,J.map_id]
  let c := PreservesCokernel.iso J (2 • 𝟙 F) ≪≫ cokernelIsoOfEq eq
  let b := ((Sheaf.functorH.{1} X.smallEtaleTopology 2).mapIso c).addCommGroupIsoToAddEquiv
  apply (topCohomology_iff_residue (fourierSeparableCurve_binaryPowerBound p dim a) (J.obj F)
    (coefficientAnnihilator_map J ann)).trans
  let H := Sheaf.functorH.{1} X.smallEtaleTopology 2
  change Subsingleton (H.obj (cokernel (2 • 𝟙 (J.obj F)))) ↔ Subsingleton (H.obj (J.obj (cokernel (2 • 𝟙 F))))
  exact ⟨fun h ↦ @Function.Injective.subsingleton _ _ _ b.injective h,
    fun h ↦ @Function.Surjective.subsingleton _ _ _ h b.surjective⟩

end DimensionGrowth.Katz
