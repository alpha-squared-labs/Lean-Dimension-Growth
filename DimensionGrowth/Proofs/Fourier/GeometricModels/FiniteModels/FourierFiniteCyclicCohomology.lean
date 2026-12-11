/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GroupCohomology.DegreeOneCocycles
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.GroupCohomology.DegreeOneCocycles

/-! Finiteness of actual derived invariants in degree one for a discrete
finite abelian module of a topologically cyclic group. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits Stacks.ContinuousCohomology Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Stacks.DiscreteModuleTopology.hasForget₂ModuleCatTopCat
  Stacks.DiscreteModuleTopology.actionDiscreteTopology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (σ : G)
    (gen : (Subgroup.zpowers σ).topologicalClosure = ⊤)

include gen in
private theorem invariant_of_fixedGenerator (N : ContinuousGModule.{u,v} G) (z : N.obj.obj.V)
    (fixed : (N.obj.obj.ρ σ).asHom.hom z = z) (g : G) : (N.obj.obj.ρ g).asHom.hom z = z := by
  let H : Subgroup G := MulAction.stabilizer G
    (show (forget₂ (Action (ModuleCat.{v} ℤ) G) TopCat).obj N.obj.obj from z)
  have hopen : IsOpen (H : Set G) := isOpen_stabilizer ℤ G N z
  have hle : Subgroup.zpowers σ ≤ H := (Subgroup.zpowers_le).mpr fixed
  have all := (Subgroup.zpowers σ).topologicalClosure_minimal hle (H.isClosed_of_isOpen hopen)
  rw [gen] at all
  exact all (show g ∈ (⊤ : Subgroup G) from trivial)

private theorem connectingEpi {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (I : C ⥤ D) [I.Additive] [PreservesFiniteLimits I] (S : ShortComplex C) (hs : S.ShortExact)
    (inj : Injective S.X₂) : ∃ δ : I.obj S.X₃ ⟶ (I.rightDerivedPlus 1).obj S.X₁, Epi δ ∧ I.map S.g ≫ δ = 0 := by
  let Δ := Stacks.DerivedIndexing.rightDerivedPlusDeltaFunctor I (Stacks.DerivedIndexing.derivedDeltaFunctorStructure I)
    (Stacks.DerivedIndexing.canonicalδ I) (fun _ _ ↦ rfl)
  have zero := Functor.isZero_rightDerivedPlus_obj_injective I 1 one_ne_zero S.X₂
  have epi : Epi (Δ.δ hs 0) := Δ.epi_δ_of_map_f_eq_zero hs 0 (zero.eq_of_tgt _ _)
  let z := rightDerivedPlusZeroIso I
  let δ : I.obj S.X₃ ⟶ (I.rightDerivedPlus 1).obj S.X₁ := z.hom.app _ ≫ Δ.δ hs 0
  have δq : I.map S.g ≫ δ = 0 := by
    change I.map S.g ≫ z.hom.app _ ≫ Δ.δ hs 0 = _
    rw [←Category.assoc,z.hom.naturality,Category.assoc]
    exact (congrArg (z.hom.app _ ≫ ·) (Δ.map_g_δ hs 0)).trans (comp_zero)
  exact ⟨δ,epi_comp' inferInstance epi,δq⟩

include gen in
/-- The first derived invariants of a finite continuous module are finite.
An invariant in the injective cokernel lifted to x gives the single
coordinate σx−x in the original finite module. Equal coordinates yield
equal connecting classes, by density of the powers of σ. -/
theorem finite_firstCohomology_of_denseGenerator (M : ContinuousGModule.{u,max u v} G) [Finite M.obj.obj.V] :
    Finite (continuousGroupCohomology.{u,v} G 1 M) := by
  classical
  let I := continuousGModuleInvariants.{u,max u v} G
  have : PreservesFiniteLimits I := preservesFiniteLimits_invariants G
  let U := continuousGModuleUnderlying.{u,max u v} G
  let P : InjectivePresentation M := Classical.choice (EnoughInjectives.presentation M)
  have : Injective P.J := P.injective
  have : Mono P.f := P.mono
  let S : ShortComplex (ContinuousGModule.{u,max u v} G) := ShortComplex.mk P.f (cokernel.π P.f) (cokernel.condition P.f)
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel P.f)) inferInstance inferInstance
  have hu := hs.map_of_exact U
  let f : M.obj.obj.V →ₗ[ℤ] P.J.obj.obj.V := P.f.hom.hom.hom.hom
  let q : P.J.obj.obj.V →ₗ[ℤ] (cokernel P.f).obj.obj.V := (cokernel.π P.f).hom.hom.hom.hom
  have exactAt : ∀ z, q z = 0 → ∃ a, f a = z := (ShortComplex.moduleCat_exact_iff _).mp hu.exact
  have surj : Function.Surjective q := hu.moduleCat_surjective_g
  obtain ⟨δ,δepi,δq⟩ := connectingEpi I S hs P.injective
  have δsurj : Function.Surjective δ := (AddCommGrpCat.epi_iff_surjective δ).mp δepi
  choose y hy using δsurj
  choose x hx using fun a ↦ surj (y a).val
  have image (a : continuousGroupCohomology.{u,v} G 1 M) : ∃ v, f v = (P.J.obj.obj.ρ σ).asHom.hom (x a) - x a := by
    apply exactAt
    have equiv : q ((P.J.obj.obj.ρ σ).asHom.hom (x a)) = ((cokernel P.f).obj.obj.ρ σ).asHom.hom (q (x a)) :=
      ConcreteCategory.congr_hom ((cokernel.π P.f).hom.hom.comm σ) (x a)
    rw [map_sub,equiv,hx]
    exact sub_eq_zero.mpr ((y a).property σ)
  choose coord hcoord using image
  apply Finite.of_injective coord
  intro a b hab
  have diff := (hcoord a).symm.trans ((congrArg f hab).trans (hcoord b))
  have fix : (P.J.obj.obj.ρ σ).asHom.hom (x a - x b) = x a - x b := by
    rw [map_sub]
    calc
      _ = ((P.J.obj.obj.ρ σ).asHom.hom (x a) - x a) - ((P.J.obj.obj.ρ σ).asHom.hom (x b) - x b) + (x a - x b) := by abel
      _ = _ := by rw [diff,sub_self,zero_add]
  let w : I.obj S.X₂ := ⟨x a - x b,invariant_of_fixedGenerator σ gen P.J _ fix⟩
  have qw : (I.map S.g) w = y a - y b := Subtype.ext (by change q (x a - x b) = _; rw [map_sub,hx,hx]; rfl)
  have killed : δ ((I.map S.g) w) = 0 := ConcreteCategory.congr_hom δq w
  rw [qw,map_sub,hy,hy,sub_eq_zero] at killed
  exact killed

end DimensionGrowth.Fourier
