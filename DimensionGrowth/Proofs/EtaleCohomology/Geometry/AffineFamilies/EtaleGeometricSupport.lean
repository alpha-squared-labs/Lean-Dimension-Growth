/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricStalkExtension
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingHypercohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleSupport
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! The SGA 4 support dimension of the module sheaf, and the support by
transcendence degree used in the separated cohomological dimension bound. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleSiteComparison Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "liftAb" => sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}

/-- Each algebraically closed field point factors over the project geometric
point at its image, respecting the original map to the scheme. -/
private theorem geometricPoint_factor {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    ∃ (x : X) (a : Spec (.of Ω) ⟶ Spec (.of (SeparableClosure (X.residueField x)))), a ≫ geometricPoint x = s := by
  obtain ⟨⟨x,φ⟩,rfl⟩ := (Scheme.SpecToEquivOfField Ω X).symm.surjective s
  let : Algebra (X.residueField x) Ω := φ.hom.toAlgebra
  let h : SeparableClosure (X.residueField x) →ₐ[X.residueField x] Ω := IsAlgClosed.lift
  refine ⟨x,Spec.map (CommRingCat.ofHom h.toRingHom), ?_⟩
  change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) _)) ≫ X.fromSpecResidueField x = _
  rw [← Category.assoc,← Spec.map_comp]
  exact congrArg (fun a ↦ Spec.map a ≫ X.fromSpecResidueField x) (CommRingCat.hom_ext (RingHom.ext h.commutes))

/-- A support dimension bound computed with the separably closed module
stalks bounds the transcendence degree of every nonzero lifted abelian
stalk on the same scheme. -/
theorem trdeg_le_of_mem_liftedSupport {K : Type} [Field K] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (G : Sheaf X.smallEtaleTopology M) (d : ℕ) (bound : supportDimLE G d) (x : X)
    (hx : x ∈ smallEtaleSupport ((liftAb).obj (underlyingAbelian G))) :
    letI : Algebra K (X.residueField x) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    Algebra.trdeg K (X.residueField x) ≤ d := by
  obtain ⟨s,hs,nonzero⟩ := hx
  have h : ¬ IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj G) := by
    intro zero
    apply nonzero
    obtain ⟨y,a,ha⟩ := geometricPoint_factor s.hom
    have hy : s.hom default = y := by
      rw [← ha,Scheme.Hom.comp_apply,Subsingleton.elim (a default) default, geometricPoint_image]
    have yx : y = x := hy.symm.trans hs
    have z := (geometricStalk_zero_iff_extension (geometricPoint y) a G).mp (yx.symm ▸ zero)
    rw [ha] at z
    let P := Scheme.pointSmallEtale s.hom
    let D := forget₂ M AddCommGrpCat.{0}
    let L := AddCommGrpCat.uliftFunctor.{1,0}
    exact (L.map_isZero (D.map_isZero z)).of_iso
      ((P.sheafFiberCompIso L).app (underlyingAbelian G) ≪≫ L.mapIso ((P.sheafFiberCompIso D).app G))
  obtain ⟨n,hd,hn⟩ := bound x h
  rw [topologicalKrullDim_closure_singleton_eq_trdeg K X f x] at hd
  have hnd : n ≤ d := by exact_mod_cast hn
  exact (Cardinal.toENat_le_natCast.mp (WithBot.coe_le_coe.mp hd)).trans (by exact_mod_cast hnd)

end DimensionGrowth.EtaleNearbyCycles
