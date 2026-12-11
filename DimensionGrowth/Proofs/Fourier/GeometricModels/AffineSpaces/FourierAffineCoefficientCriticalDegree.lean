/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricAffineBinarySupport
public import Mathlib.Algebra.Module.ZMod
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison

/-! Dimension shifting at a fixed finite exponent on the small étale site.
For sheaves killed by m, it suffices to test the single critical degree.
The test can be stated on sheaves of ℤ/m-modules. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth
open EllipticArtinSchreier
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{1}
variable {X : Scheme.{0}}
local notation "J" => X.smallEtaleTopology
local instance : EnoughInjectives (Sheaf (J) Ab) := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} _ _

/-- Multiplication by a positive integer on an injective abelian étale
sheaf is an epimorphism. -/
theorem fourierInjective_nsmul_epi (I : Sheaf (J) Ab) [Injective I] (m : ℕ) (pos : 0 < m) :
    Epi (m • 𝟙 I) := by
  obtain ⟨G,p,free,ep⟩ := ModuleSheafCohomology.exists_isTorsionFree_epi (J) I
  have mon : Mono (m • 𝟙 G) := by
    apply (sheafToPresheaf (J) Ab).mono_of_mono_map
    have monU (U : X.Etaleᵒᵖ) : Mono (((sheafToPresheaf (J) Ab).map (m • 𝟙 G)).app U) := by
      apply (AddCommGrpCat.mono_iff_injective _).mpr
      have := free U
      change Function.Injective (fun x : G.obj.obj U ↦ m • x)
      have h : Function.Injective (fun x : G.obj.obj U ↦ (m : ℤ) • x) := IsSMulRegular.of_ne_zero (by exact_mod_cast pos.ne')
      simpa only [natCast_zsmul] using h
    exact NatTrans.mono_of_mono_app _
  let v := Injective.factorThru p (m • 𝟙 G)
  have hv : v ≫ (m • 𝟙 I) = p := by
    rw [Preadditive.comp_nsmul,Category.comp_id]
    simpa only [Preadditive.nsmul_comp,Category.id_comp] using Injective.comp_factorThru p (m • 𝟙 G)
  exact epi_of_epi_fac hv

/-- The m-torsion of an injective abelian sheaf has no cohomology in
degrees at least two. -/
theorem fourierInjectiveKernel_high (I : Sheaf (J) Ab) [Injective I] (m : ℕ) (pos : 0 < m) (s : ℕ) :
    Subsingleton (Sheaf.H.{1} (kernel (m • 𝟙 I)) (s+2)) := by
  let t := m • 𝟙 I
  have : Epi t := fourierInjective_nsmul_epi I m pos
  let L := ShortComplex.mk (kernel.ι t) t (kernel.condition t)
  have ex : L.ShortExact := {
    exact := ShortComplex.exact_of_f_is_kernel L (kernelIsKernel t)
    mono_f := inferInstanceAs (Mono (kernel.ι t))
    epi_g := inferInstanceAs (Epi t) }
  have h₃ : Subsingleton (Sheaf.H.{1} L.X₃ (s+1)) := Abelian.Ext.subsingleton_of_injective _ I s
  have h₂ : Subsingleton (Sheaf.H.{1} L.X₂ (s+2)) := Abelian.Ext.subsingleton_of_injective _ I (s+1)
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ ex x (h₂.elim _ 0) (n₀:=s+1) rfl
  rw [←hy,h₃.elim y 0,map_zero]

/-- An arbitrary positive-exponent bound is equivalent to its single
critical degree on that same category of sheaves. -/
theorem fourierAnnihilatorBound_iff_critical (m d : ℕ) (pos : 0 < m) :
    FourierAnnihilatorBound X m d ↔
      ∀ F : Sheaf (J) Ab, m • 𝟙 F=0 → Subsingleton (Sheaf.H.{1} F (d+1)) := by
  refine ⟨fun H F ann ↦ H F ann _ (by omega),?_⟩
  intro base F ann q high
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ q by omega)
  rw [hs]
  clear hs high q
  induction s generalizing F with
  | zero => exact base F ann
  | succ s ih =>
    let I := Injective.under F
    let u := Injective.ι F
    let t := m • 𝟙 I
    have ht : u ≫ t=0 := by
      rw [Preadditive.comp_nsmul,Category.comp_id]
      simpa only [Preadditive.nsmul_comp,Category.id_comp,zero_comp] using congrArg (· ≫ u) ann
    let v := kernel.lift t u ht
    have : Mono v := mono_of_mono_fac (kernel.lift_ι t u ht)
    let L := ShortComplex.mk v (cokernel.π v) (cokernel.condition v)
    have ex : L.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel L (cokernelIsCokernel v)
      mono_f := inferInstanceAs (Mono v)
      epi_g := inferInstanceAs (Epi (cokernel.π v)) }
    have annK : m • 𝟙 (kernel t)=0 := by
      rw [← cancel_mono (kernel.ι t),zero_comp,Preadditive.nsmul_comp,Category.id_comp,
        ← Category.comp_id (kernel.ι t),← Preadditive.comp_nsmul]
      exact kernel.condition t
    have h₃ := ih L.X₃ (EtaleCompactSections.coefficientAnnihilator_epi (cokernel.π v) annK)
    have h₂ : Subsingleton (Sheaf.H.{1} L.X₂ (d+1+s+1)) := by
      rw [show d+1+s+1=(d+s)+2 by omega]
      exact fourierInjectiveKernel_high I m pos _
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ ex x (h₂.elim _ 0) (n₀:=d+1+s) rfl
    rw [←hy,h₃.elim y 0,map_zero]

/-- The canonical module-valued lift of a sheaf killed by m. Forgetting
its scalar structure recovers the input abelian sheaf. -/
def fourierZModSheaf (m : ℕ) (F : Sheaf (J) Ab) (ann : m • 𝟙 F=0) :
    Sheaf (J) (ModuleCat.{1} (ZMod m)) := by
  have kill (U : X.Etaleᵒᵖ) (x : F.obj.obj U) : m • x=0 := by
    exact congrArg (fun g : F ⟶ F ↦ g.hom.app U x) ann
  let modU (U : X.Etaleᵒᵖ) := AddCommGroup.zmodModule (kill U)
  let M : X.Etaleᵒᵖ ⥤ ModuleCat.{1} (ZMod m) := {
    obj U := @ModuleCat.of (ZMod m) _ (F.obj.obj U) _ (modU U)
    map {U V} g := by
      letI := modU U
      letI := modU V
      exact ModuleCat.ofHom ((F.obj.map g).hom.toZModLinearMap m)
    map_id U := by ext x; exact congrArg (fun h ↦ h x) (F.obj.map_id U)
    map_comp f g := by ext x; exact congrArg (fun h ↦ h x) (F.obj.map_comp f g) }
  refine ⟨M,?_⟩
  rw [Presheaf.isSheaf_iff_isLimit]
  intro U S cover
  have h := (Presheaf.isSheaf_iff_isLimit _ _).mp F.property S cover
  exact h.map fun a ↦ isLimitOfReflects (forget₂ (ModuleCat.{1} (ZMod m)) Ab) a

/-- A single test on ℤ/m-module sheaves gives the full exponent bound. -/
theorem fourierAnnihilatorBound_of_zmodCritical (m d : ℕ) (pos : 0 < m)
    (test : ∀ M : Sheaf (J) (ModuleCat.{1} (ZMod m)), Subsingleton (Sheaf.H.{1}
      ((sheafCompose (J) (forget₂ (ModuleCat.{1} (ZMod m)) Ab)).obj M) (d+1))) :
    FourierAnnihilatorBound X m d := by
  apply (fourierAnnihilatorBound_iff_critical m d pos).mpr
  intro F ann
  exact test (fourierZModSheaf m F ann)

/-- The untwisted geometric Fourier support test requires one ordinary
cohomology degree of ℤ/2-module sheaves on each standard affine d-space. -/
theorem geometricRanks_fourierSupport_of_zmodCritical (E : EtaleData) (ι : Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (spaces : ∀ (k : Type) [Field k] [Fintype k], ringChar k≠2 → ∀ e : ℕ,
      let X := Spec (.of (MvPolynomial (Fin (e+2)) (Alg k)))
      ∀ M : Sheaf X.smallEtaleTopology (ModuleCat.{1} (ZMod 2)), Subsingleton (Sheaf.H.{1}
        ((sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{1} (ZMod 2)) Ab)).obj M) (e+3)))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k≠2 → ∀ e,
      FourierFiniteEtaleAffineBinaryBound (Alg k) (e+2)) : Claim.fourierSupport (E.withGeometricRanks ι) :=
  geometricRanks_fourierSupport_of_affineBinaryBound E ι fourier
    (fun k _ _ odd e ↦ fourierAnnihilatorBound_of_zmodCritical 2 (e+2) (by decide) (spaces k odd e)) top

end DimensionGrowth
