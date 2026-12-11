/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierQuasiFiniteAdicShriek
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteTableLisse
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LowerShriekLocallyConstantClosure
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFlatLevelZeroDegreeZero

/-! Lissity on the entire finite étale chart for the integral character
tower and its ordinary compact direct images. -/
@[expose] public noncomputable section
open AlgebraicGeometry SmallEtale CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf CategoryTheory.LAdicTower
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  signedAdicGenericAdjoint signedAdicGenericOverSheafify signedAdicGenericSheafify
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- For every compactification of a finite morphism, compact image in
degree zero of a torsion sheaf is its ordinary finite direct image. -/
@[no_expose] def finiteLowerShriekZeroIso {X Y : Scheme.{0}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Y) [IsFinite f]
    (j : CompactificationOf (Over.mk f)) (Λ : Type) [CommRing Λ] (F : EtaleModules.{0,0} Λ X)
    (m : ℕ) (hm : 0 < m) (kill : m • 𝟙 F = 0) :
    (lowerShriekHomology Λ f j 0).obj F ≅ (etaleModuleDirectImage.{0,0} Λ f).obj F := by
  let S := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ X) 0
  let K := S.obj F
  have hk : m • 𝟙 K = 0 := by
    change m • 𝟙 (S.obj F) = 0
    rw [←S.map_id,←S.map_nsmul,kill,S.map_zero]
  have : LocallyOfFiniteType f := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType f).mp ‹IsFinite f›).2
  let jp := CompactificationOf.ofProper f
  let change := (derivedLowerShriekCompactificationIso f j jp Λ).app
    ⟨K,isTorsionPlus_of_nsmul_id_eq_zero K m hm hk⟩
  let push := (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso
    (etaleModuleDirectImage.{0,0} Λ f) 0).app F
  exact lowerShriekHomologyIsoHomologyDerivedLowerShriek Λ f j F 0 ≪≫
    (DerivedCategory.Plus.homologyFunctor _ 0).mapIso (change ≪≫ (derivedLowerShriekOfProperIso Λ f).app K ≪≫ push.symm) ≪≫
    Stacks.DerivedCategoryPlus.homologySingleFunctorIso 0 _

variable (B : BigEtaleSite.{0}) {X Y : B.Scheme} [IsNoetherian X.obj] [IsNoetherian Y.obj]
  (f : X ⟶ Y) [IsFinite (B.inclusion.map f)] [Etale (B.inclusion.map f)]
  (j : CompactificationOf (Over.mk (B.inclusion.map f))) (G : LAdicSheaf.{0,1} B X 2)

include f in
/-- A finite étale parameter projection preserves adic lissity in degree
zero on the whole base for every compactification. All positive ordinary
adic compact images are lisse there as well. -/
theorem finiteEtale_adicShriek_isLisse (lisse : G.IsLisse) (i : ℕ) :
    (LAdicSheaf.higherDirectImageShriek B 2 f j G i).IsLisse := by
  cases i with
  | succ i => exact quasiFinite_adicShriek_isLisse B f j G (i+1) (Nat.succ_pos _)
  | zero =>
    apply LAdicSheaf.isLisse_higherDirectImageShriek B 2 f j G 0
    intro n
    let D := LAdicSheaf.flatModel B 2 G
    let F := (LAdicSheaf.padicTower B X 2 D).obj (op n)
    have loc := LAdicSheaf.isFiniteTypeLocallyConstant_padicTower_of_isLisse B X 2 D
      (LAdicSheaf.isLisse_flatModel B 2 G lisse) n
    have hn : IsNoetherian (B.inclusion.obj Y) := ‹IsNoetherian Y.obj›
    let : CompactSpace (B.inclusion.obj Y) := hn.toCompactSpace
    let : QuasiSeparatedSpace (B.inclusion.obj Y) := @IsLocallyNoetherian.quasiSeparatedSpace _ hn.toIsLocallyNoetherian
    let E := finiteLowerShriekZeroIso (B.inclusion.map f) j ℤ_[2] F (2^(n+1)) (by positivity)
      (LAdicSheaf.pow_nsmul_id_padicTower_obj B 2 D n)
    exact isFiniteTypeLocallyConstant_congr _ ℤ_[2] E.symm
      (isFiniteTypeLocallyConstant_finiteEtalePushforward_modules.{0,0,0} (B.inclusion.map f) ℤ_[2] F loc)

section Signed

open BettiPhaseGraph EllipticArtinSchreier
variable {k L A : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
    [CommRing A] [Algebra L A] [Nontrivial A] [ConnectedSpace (Spec (.of A))] [IsNoetherianRing A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (unit : IsUnit u) (two : IsUnit (2:A))
    (x : GeometricPoint (Spec (.of A))) (hA : B.Contains (Spec (.of A)))
local notation "shriek₂" g:arg => @LAdicSheaf.higherDirectImageShriek B 2 Nat.fact_prime_two
  (signedAdicGenericAdjoint B) (signedAdicGenericOverSheafify B) (signedAdicGenericSheafify B) _ _ _ _ g
local notation "Gₛ" => signedOrderAdicSheaf (L:=L) ι ψ r u unit two x B hA
local instance finiteEtaleAdicSourceNoetherian : IsNoetherian (B.obj _ hA).obj :=
  inferInstanceAs (IsNoetherian (Spec (.of A)))

/-- The complete signed character-order tower is lisse in all compact
direct-image degrees on a finite étale parameter chart; its positive
levels vanish at every precision. -/
theorem signedOrderAdic_finiteEtaleShriek (g : B.obj _ hA ⟶ Y)
    [IsFinite (B.inclusion.map g)] [Etale (B.inclusion.map g)]
    (compact : CompactificationOf (Over.mk (B.inclusion.map g))) :
    (∀ i, ((shriek₂ g) compact (Gₛ) i).IsLisse) ∧
      ∀ i n, IsZero ((LAdicSheaf.padicTower B Y 2
        ((shriek₂ g) compact (Gₛ) (i+1))).obj (op n)) :=
  ⟨finiteEtale_adicShriek_isLisse B g compact (Gₛ)
      (signedOrderAdic_isLisse (L:=L) ι ψ r u unit two x B hA),
    fun i n ↦ quasiFinite_adicShriek_padicLevel_isZero B g compact (Gₛ) (i+1) (Nat.succ_pos i) n⟩


section Table

open scoped TensorProduct
variable (S : Type) [CommRing S] [IsNoetherianRing S] (hS : B.Contains (Spec (.of S)))
local instance finiteTableAdicTargetNoetherian : IsNoetherian (B.obj _ hS).obj :=
  inferInstanceAs (IsNoetherian (Spec (.of S)))

/-- The explicit table discriminant works for every dyadic precision
and every ordinary compact direct-image degree simultaneously, after any
specialization where the equation becomes invertible. -/
theorem signedOrderAdic_finiteTableShriek {K : Type} [CommRing K] {p d h : ℕ}
    (I : Ideal (Poly K p)) (A₀ : Type) [CommRing A₀] [Algebra (Poly K p ⧸ I) A₀]
    (e : Module.Basis (Fin d) (Poly K p ⧸ I) A₀) (c : Fin d → Fin d → Fin d → Poly K p)
    (table : ∀ i j l, Ideal.Quotient.mk I (c i j l) = e.repr (e i * e j) l)
    (bound : ∀ i j l, (c i j l).totalDegree ≤ h)
    [Algebra (Poly K p ⧸ I) S] [Algebra S A] (pres : A ≃ₐ[S] S ⊗[Poly K p ⧸ I] A₀)
    (good : IsUnit (algebraMap (Poly K p ⧸ I) S (Ideal.Quotient.mk I (FiniteTable.equation c))))
    (g : B.obj _ hA ⟶ B.obj _ hS) (projection : B.inclusion.map g = Spec.algebraMap S A)
    (compact : CompactificationOf (Over.mk (B.inclusion.map g))) :
    (FiniteTable.equation c).totalDegree ≤ d*(h+h) ∧
      (∀ i, ((shriek₂ g) compact (Gₛ) i).IsLisse) ∧
      ∀ i n, IsZero ((LAdicSheaf.padicTower B (B.obj _ hS) 2
        ((shriek₂ g) compact (Gₛ) (i+1))).obj (op n)) := by
  let fin := Module.Finite.of_basis ((e.baseChange S).map pres.symm.toLinearEquiv)
  have := (FiniteTable.etale_baseChange_iff I A₀ e c table S).mpr good
  let et := Algebra.Etale.of_equiv pres.symm
  let : IsFinite (B.inclusion.map g) := projection ▸ (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap S A))).mpr
    (RingHom.finite_algebraMap.mpr fin)
  let : Etale (B.inclusion.map g) := projection ▸
    (HasRingHomProperty.Spec_iff (P:=@Etale)).mpr (RingHom.etale_algebraMap.mpr et)
  exact ⟨FiniteTable.equation_degree c bound,
    signedOrderAdic_finiteEtaleShriek B (L:=L) ι ψ r u unit two x hA g compact⟩

end Table

end Signed
end DimensionGrowth.Fourier
