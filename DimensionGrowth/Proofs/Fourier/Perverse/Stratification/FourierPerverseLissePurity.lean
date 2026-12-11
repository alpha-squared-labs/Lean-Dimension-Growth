/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseZeroSupportPurity
import StacksFrontier.Algebra.Module.Injective.ZModCharacters
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.FiniteEtaleExt
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import StacksFrontier.AlgebraicGeometry.Curves.NodeEtaleLocal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity

/-! Ext² from a closed-point-supported sheaf to an arbitrary locally
constant finite sheaf on a smooth variety of dimension at least two. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

/-- The identity of a finite coefficient power splits as a finite sum of
maps through the lifted rank-one coefficient used by the étale site. -/
theorem finitePower_identity_sum (F : Type) [CommRing F] (ι : Type 1) [Fintype ι] :
    ∃ (α : Fin (Fintype.card ι) → (ModuleCat.of F (ι → F) ⟶ ModuleCat.of F (ULift.{1} F)))
      (β : Fin (Fintype.card ι) → (ModuleCat.of F (ULift.{1} F) ⟶ ModuleCat.of F (ι → F))),
      ∑ i, α i ≫ β i = 𝟙 _ := by
  classical
  let M := ModuleCat.of F (ι → F)
  let b := (Pi.basisFun F ι).reindex (Fintype.equivFin ι)
  let L := ModuleCat.of F (ULift.{1} F)
  let α (i : Fin (Fintype.card ι)) : M ⟶ L :=
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp (b.coord i))
  let β (i : Fin (Fintype.card ι)) : L ⟶ M :=
    ModuleCat.ofHom ((LinearMap.smulRight (LinearMap.id (R := F)) (b i)).comp ULift.moduleEquiv.toLinearMap)
  refine ⟨α,β,?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_sum,LinearMap.sum_apply]
  change ∑ i, b.repr x i • b i = x
  exact b.sum_repr x

private theorem map_finitePower_zero_of_unit (F : Type) [CommRing F]
    (J : ModuleCat.{1} F ⥤ AddCommGrpCat.{1}) [J.Additive]
    (h : IsZero (J.obj (ModuleCat.of F (ULift.{1} F)))) (ι : Type 1) [Fintype ι] :
    IsZero (J.obj (ModuleCat.of F (ι → F))) := by
  obtain ⟨α,β,eq⟩ := finitePower_identity_sum F ι
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [←J.map_id,←eq,J.map_sum]
  exact Finset.sum_eq_zero (fun i _ ↦ by rw [Functor.map_comp,h.eq_zero_of_tgt (J.map (α i)),zero_comp])

variable (k : Type) [Field k] [IsAlgClosed k] (ℓ : ℕ) [NeZero ℓ] (hi : IsUnit (ℓ : k))
  {X : Scheme.{0}} [IsNoetherian X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
  (d : ℕ) [SmoothOfRelativeDimension d p]
local notation "Λ" => ZMod ℓ
local notation "A" => EtaleModules.{0,0} Λ X
local notation "supp" F:arg => smallEtaleSupport ((etaleModuleForgetAb.{0,0} Λ X).obj F)

/-- The full set of characters embeds a finite cyclic-coefficient module
into a finite free one with finite cokernel. -/
theorem exists_finitePower_shortExact (N : ℕ) [NeZero N] (M : ModuleCat.{1} (ZMod N))
    (fg : Module.Finite (ZMod N) M) :
    ∃ (ι : Type 1) (_ : Fintype ι) (Q : ModuleCat.{1} (ZMod N)) (_ : Module.Finite (ZMod N) Q)
      (u : M ⟶ ModuleCat.of (ZMod N) (ι → ZMod N)) (v : ModuleCat.of (ZMod N) (ι → ZMod N) ⟶ Q)
      (w : u ≫ v = 0), (ShortComplex.mk u v w).ShortExact := by
  classical
  let R := ZMod N
  let ι := M →ₗ[R] R
  have : Finite M := Module.finite_of_finite R
  have : Finite ι := Finite.of_injective (fun χ : ι ↦ (χ : M → R)) DFunLike.coe_injective
  let := Fintype.ofFinite ι
  let u : M ⟶ ModuleCat.of R (ι → R) := ModuleCat.ofHom (LinearMap.pi fun χ : ι ↦ χ)
  have : Mono u := (ModuleCat.mono_iff_injective u).mpr (by
    intro x y eq
    by_contra neq
    obtain ⟨χ,hχ⟩ := exists_zmodLinearMap_apply_ne_zero (m := N) (sub_ne_zero.mpr neq)
    exact hχ (by rw [map_sub,sub_eq_zero]; exact congrFun eq χ))
  exact ⟨ι,inferInstance,cokernel u,Module.Finite.of_surjective (cokernel.π u).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance),u,cokernel.π u,cokernel.condition u,
    ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel u)⟩⟩

omit [AlgebraicGeometry.IsNoetherian X] in
/-- A vanishing range into the unit sheaf extends to every finite constant
module over the same cyclic coefficient ring. -/
theorem ext_constant_vanish_of_unit (P : A) (bound : ℕ)
    (unit : ∀ n < bound, Subsingleton (Ext.{1} P (unitSheaf (X := X) ℓ) n))
    (M : ModuleCat.{1} Λ) (fg : Module.Finite Λ M) (q : ℕ) (hq : q < bound) :
    Subsingleton (Ext.{1} P ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} Λ)).obj M) q) := by
  let C := constantSheaf X.smallEtaleTopology (ModuleCat.{1} Λ)
  have free : ∀ (ι : Type 1) [Fintype ι] (n : ℕ), n < bound →
      Subsingleton (Ext.{1} P (C.obj (ModuleCat.of Λ (ι → Λ))) n) := by
    intro ι _ n hn
    let J := C ⋙ extFunctorObj.{1} P n
    have a := unit n hn
    exact AddCommGrpCat.isZero_iff_subsingleton.mp (map_finitePower_zero_of_unit Λ J
      (AddCommGrpCat.isZero_iff_subsingleton.mpr a) ι)
  induction q generalizing M with
  | zero =>
    obtain ⟨ι,fi,Q,_,u,v,w,ex⟩ := exists_finitePower_shortExact ℓ M fg
    have : Mono u := ex.mono_f
    have : Subsingleton (Ext.{1} P (C.obj (ModuleCat.of Λ (ι → Λ))) 0) := free ι 0 hq
    have : Subsingleton (P ⟶ C.obj (ModuleCat.of Λ (ι → Λ))) := (Ext.mk₀_bijective _ _).1.subsingleton
    have : Subsingleton (P ⟶ C.obj M) := (show Function.Injective (fun f : P ⟶ C.obj M ↦ f ≫ C.map u)
      from fun _ _ eq ↦ (cancel_mono (C.map u)).1 eq).subsingleton
    exact Ext.homEquiv₀.subsingleton
  | succ n ih =>
    obtain ⟨ι,fi,Q,fgQ,u,v,w,ex⟩ := exists_finitePower_shortExact ℓ M fg
    let S := (ShortComplex.mk u v w).map C
    have seq : S.ShortExact := ex.map_of_exact C
    have : Subsingleton (Ext.{1} P S.X₂ (n+1)) := free ι (n+1) hq
    have : Subsingleton (Ext.{1} P S.X₃ n) := ih Q fgQ (by omega)
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₁ P seq x (Subsingleton.elim _ _) rfl
    simpa [Subsingleton.elim y 0] using hy.symm

include hi p in
/-- Purity below 2d for every finite constant module over the cyclic
coefficient ring. Embed into a finite free module by all its characters
and descend through the Ext exact sequence. -/
theorem closedStalks_ext_constant_vanish (P : A) (hc : IsConstructibleEtaleModule Λ P)
    (cl : ∀ x ∈ (supp P), IsClosed ({x} : Set X)) (M : ModuleCat.{1} Λ)
    (fg : Module.Finite Λ M) (q : ℕ) (hq : q < 2*d) :
    Subsingleton (Ext.{1} P ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} Λ)).obj M) q) :=
  ext_constant_vanish_of_unit ℓ P (2*d) (closedStalks_ext_unit_vanish k p ℓ hi d P hc cl) M fg q hq

include hi p in
/-- A finite étale trivialization removes the target monodromy. The
cokernel of its unit is lisse, so its Ext¹ from the punctual source
vanishes by normality. -/
theorem closedStalks_ext_two_lisse_vanish [IsIntegral X] [IsNormal X] (hd : 2 ≤ d)
    (P : A) (hc : IsConstructibleEtaleModule Λ P) (pt : IsPunctualEtaleModule Λ P)
    (cl : ∀ x ∈ (supp P), IsClosed ({x} : Set X)) (L : A)
    (ls : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ X.smallEtaleTopology L) :
    Subsingleton (Ext.{1} P L 2) := by
  obtain ⟨T,ft,ne,M,fg,⟨triv⟩⟩ := exists_finiteEtale_trivialization
    (isGeometricallyUnibranch_of_isNormal (X := X)) ls
  let v : T.left ⟶ X := T.hom
  have : Etale v := T.prop
  have : IsFinite v := ft
  have : Surjective v := ⟨by
    rw [← Set.range_eq_univ]
    exact IsClopen.eq_univ ⟨v.isClosedMap.isClosed_range,v.isOpenMap.isOpen_range⟩ (Set.range_nonempty _)⟩
  have : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian v
  have : CompactSpace T.left := QuasiCompact.compactSpace_of_compactSpace v
  have : IsNoetherian T.left := ⟨⟩
  have : SmoothOfRelativeDimension d (v ≫ p) := SmoothOfRelativeDimension.etale_comp d v p
  let I := etaleModuleInverseImage.{0,0} Λ v
  let D := etaleModuleDirectImage.{0,0} Λ v
  have cl' : ∀ x ∈ smallEtaleSupport ((etaleModuleForgetAb.{0,0} Λ T.left).obj (I.obj P)),
        IsClosed ({x} : Set T.left) := by
    rintro x ⟨s,hs,live⟩
    apply Stacks.Curves.isClosed_singleton_of_quasiFinite_preimage v x
    exact cl _ ⟨s.map v,congrArg v.base hs,fun h ↦ live ((isZero_perverseStalk_pullback_iff Λ v s P).mpr h)⟩
  have hconst := closedStalks_ext_constant_vanish k ℓ hi (v ≫ p) d (I.obj P)
    (isConstructibleEtaleModule_etaleModuleInverseImage Λ v P hc) cl' M fg 2 (by omega)
  have ext₂ : Subsingleton (Ext.{1} P (D.obj (I.obj L)) 2) := by
    have ht := Stacks.CohomologyVanishing.subsingleton_ext_of_iso_target
      (etaleModuleInverseImageIsoConstantOfOverPullback T Λ L M triv).symm 2 hconst
    let : Subsingleton (Ext.{1} ((etaleModuleInverseImage.{0,0} Λ v).obj P) (I.obj L) 2) := ht
    exact (extDirectImageAddEquiv Λ v P (I.obj L) 2).injective.subsingleton
  let u := (etaleModuleInverseImageAdj.{0,0} Λ v).unit.app L
  have hu : Mono u := mono_etaleModuleInverseImageAdj_unit_app Λ v L
  let S := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
  have ex : S.ShortExact := ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel u)⟩
  have lc := Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{0,1,0,0} _ Λ u ls
    (isFiniteTypeLocallyConstant_directImage_inverseImage Λ v L ls)
  have ext₁ := subsingleton_ext_one_of_isPunctual_of_isLocallyConstantWith Λ pt _ lc
  apply subsingleton_of_forall_eq 0
  intro x
  let : Subsingleton (Ext.{1} P S.X₂ 2) := ext₂
  let : Subsingleton (Ext.{1} P S.X₃ 1) := ext₁
  obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₁ P ex x (Subsingleton.elim _ _) (show 1+1=2 by decide)
  simpa [Subsingleton.elim y 0] using hy.symm

end DimensionGrowth.Fourier
