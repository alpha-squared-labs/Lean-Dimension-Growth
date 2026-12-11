/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixQuaternaryLineFibre
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairDescent

/-! Uniqueness of the projective base line and descent to the field of
the given six quadratic outputs. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem vectorPlane_in_base (M : NormalForms k 4 6) (U : Submodule k (Vec k 4))
    (base : linearPoints U⊆M.base) (y : Vec k 4) (hy : y∈U) : M.mapValue y=0 := by
  by_cases zero : y=0
  · exact zero ▸ M.quadraticValue_origin
  let p := Projectivization.mk k y zero
  obtain ⟨s,hs⟩ := Projectivization.exists_smul_eq_mk_rep k y zero
  have rep : (s:k) • y=p.rep := hs
  have ground := base (show p∈linearPoints U from (show p.rep∈U from rep ▸ U.smul_mem (s:k) hy))
  change M.mapValue p.rep=0 at ground
  rw [←rep,M.quadraticValue_scale] at ground
  exact (smul_eq_zero.mp ground).resolve_left (pow_ne_zero _ s.ne_zero)

/-- Every infinite base of six independent quaternary quadrics has a
unique vector plane of common zeros, even if an extra zero ray occurs. -/
theorem sixQuaternary_uniqueBaseLine [Infinite k] (M : NormalForms k 4 6) (infinite : M.base.Infinite) :
    ∃! U : Submodule k (Vec k 4),finrank k U=2 ∧ ∀ y∈U,M.mapValue y=0 := by
  obtain ⟨U,two,base⟩ := sixQuaternary_infiniteBase_line M infinite
  obtain ⟨e,A,_,one,frame,values⟩ := sixQuaternary_baseLine_quotient M U two base
  refine ⟨U,⟨two,vectorPlane_in_base M U base⟩,?_⟩
  rintro W ⟨dim,van⟩
  apply Submodule.eq_of_le_of_finrank_le _ (two.trans dim.symm).le
  have standard (t : Vec k 4) (inPlane : t 0=0 ∧ t 1=0) : e t∈U := by
    have eq : baseLineCoordinates k ![t 2,t 3]=t := by
      funext i
      fin_cases i
      · exact inPlane.1.symm
      · exact inPlane.2.symm
      · rfl
      · rfl
    simpa only [eq] using frame ![t 2,t 3]
  by_cases extra : ∃ p : Vec k 4, (p 0≠0 ∨ p 1≠0) ∧ A (baseLineQuadraticValue p)=0
  swap
  · intro y hy
    obtain ⟨t,rfl⟩ := e.surjective y
    apply standard
    by_contra! h
    exact extra ⟨t,or_iff_not_imp_left.mpr (fun zero ↦ h (not_not.mp zero)),(values t).symm.trans (van _ hy)⟩
  obtain ⟨p,off,atP⟩ := extra
  let P := k ∙ e p
  have cover : (W : Set (Vec k 4))⊆(U : Set _) ∪ (P : Set _) := by
    intro y hy
    obtain ⟨t,rfl⟩ := e.surjective y
    rcases (baseLineQuotient_zeroFibre A one p off atP t).mp ((values t).symm.trans (van _ hy)) with plane | ray
    · exact Or.inl (standard t plane)
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ray
    exact Or.inr (Submodule.mem_span_singleton.mpr ⟨a,(e.map_smul a p).symm⟩)
  refine (plane_le_one_of_union W U P cover).resolve_right fun small ↦ ?_
  have np : p≠0 := fun zero ↦ off.elim (· (congrFun zero 0)) (· (congrFun zero 1))
  have rank : finrank k P=1 := finrank_span_singleton (e.map_ne_zero_iff.mpr np)
  have low := Submodule.finrank_mono small
  omega

/-- If the geometric base is infinite, the unique geometric line is
defined over any perfect field of presentation, including both number
fields and their finite residue fields. -/
theorem sixQuaternary_groundBaseLine {K : Type} [Field K] [IsGalois K (Alg K)]
    (H : NormalForms K 4 6) (M : NormalForms (Alg K) 4 6)
    (over : ∀ i,M.outputs i=geometric (H.outputs i)) (infinite : M.base.Infinite) :
    ∃ U : Submodule K (Vec K 4),finrank K U=2 ∧ (∀ y∈baseSpace U,M.mapValue y=0) ∧
      ∀ W : Submodule (Alg K) (Vec (Alg K) 4), finrank (Alg K) W=2 →
        (∀ y∈W,M.mapValue y=0) → W=baseSpace U := by
  obtain ⟨S,⟨two,van⟩,unique⟩ := sixQuaternary_uniqueBaseLine M infinite
  have desc : baseSpace (planeFieldPoints K S)=S := by
    apply baseSpace_of_galoisStable
    intro σ
    apply congrArg SetLike.coe (unique (geometricPlaneAction 4 σ S) ⟨(geometricPlaneAction_finrank σ S).trans two,?_⟩)
    rintro _ ⟨u,hu,rfl⟩
    funext i
    have fixed : map σ.toRingHom (M.outputs i)=M.outputs i := by
      rw [over,geometric,MvPolynomial.map_map]
      exact congrArg (fun h : K →+* Alg K ↦ map h (H.outputs i)) (RingHom.ext σ.commutes)
    have eq := MvPolynomial.map_eval σ.toRingHom u (M.outputs i)
    rw [fixed,show eval u (M.outputs i)=0 from congrFun (van u hu) i,map_zero] at eq
    exact eq.symm
  refine ⟨planeFieldPoints K S,?_,?_⟩
  · rwa [←baseSpace_finrank,desc]
  · rw [desc]
    exact ⟨van,fun W dim zeros ↦ unique W ⟨dim,zeros⟩⟩

/-- Descent followed by the seven-coordinate presentation over the
original field works uniformly once that field has at least three elements. -/
theorem sixQuaternary_groundLineQuotient {K : Type} [Field K] [IsGalois K (Alg K)]
    (S : Finset K) (size : 2<S.card) (H : NormalForms K 4 6) (M : NormalForms (Alg K) 4 6)
    (over : ∀ i,M.outputs i=geometric (H.outputs i)) (infinite : M.base.Infinite) :
    ∃ (e : Vec K 4 ≃ₗ[K] Vec K 4) (A : Vec K 7 →ₗ[K] Vec K 6),
      Function.Surjective A ∧ finrank K A.ker=1 ∧ ∀ t,H.mapValue (e t)=A (baseLineQuadraticValue t) := by
  obtain ⟨U,dim,van,_⟩ := sixQuaternary_groundBaseLine H M over infinite
  have base : linearPoints U⊆H.base := by
    intro p hp
    let ι := algebraMap K (Alg K)
    have member : extendVec ι p.rep∈baseSpace U := Submodule.subset_span ⟨p.rep,hp,rfl⟩
    funext i
    apply ι.injective
    have hv : eval (extendVec ι p.rep) (M.outputs i)=0 := congrFun (van _ member) i
    rw [over] at hv
    exact ((MvPolynomial.map_eval ι p.rep (H.outputs i)).trans hv).trans (map_zero ι).symm
  obtain ⟨e,A,onto,one,_,eq⟩ := sixQuaternary_baseLine_quotient_of_grid S size H U dim base
  exact ⟨e,A,onto,one,eq⟩

end DimensionGrowth
