/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveGoodOffsets
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarResidueGraphRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockHessianGeometry
import Mathlib.Algebra.MvPolynomial.Funext

/-! The unramified ternary direction and its line-free offsets on the same
geometric residue field, in the integer graph actually used for counting. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

private theorem geometricShear_noSpace {k : Type} [Field k] {b : ℕ}
    (F : Poly k (3+(b+3))) (hom : F.IsHomogeneous 3)
    (small : dimAtMost (singularCone (geometric F)) (b+1:ℕ))
    (L : Vec k 3 →ₗ[k] Vec k (b+3)) (U : Submodule (Alg k) (Vec (Alg k) (3+(b+3))))
    (width : finrank (Alg k) U=(b+3)+1) :
    ∃ x∈U,eval x (geometric (linearPullback (polarGraphShear L) F))≠0 := by
  let T := polarGraphShear L
  let ι := algebraMap k (Alg k)
  let P := (T.toMatrix'.map ι).mulVecLin
  have onto : Function.Surjective T := by
    intro v
    refine ⟨Fin.append (front v) (back v-L (front v)),?_⟩
    rw [show T=polarGraphShear L from rfl,polarGraphShear_append,sub_add_cancel]
    exact Fin.append_castAdd_natAdd
  have sur : Function.Surjective P := by
    have ground : Function.Surjective T.toMatrix'.mulVec := fun y ↦ by
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x,T.toMatrix'_mulVec x⟩
    obtain ⟨J,right⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp ground
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨J.map ι,by rw [←Matrix.map_mul,right,Matrix.map_one _ ι.map_zero ι.map_one]⟩
  have inj := (LinearMap.injective_iff_surjective (f:=P)).mpr sur
  have rank : finrank (Alg k) (U.map P)=b+4 := (Submodule.equivMapOfInjective P inj U).finrank_eq.symm.trans width
  have base : geometric (linearPullback T F)=linearPullback P (geometric F) := linearPullback_baseChange ι T F
  by_contra! all
  have vanish : ∀ x∈U.map P,eval x (geometric F)=0 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [←eval_linearPullback,←base]
    exact all x hx
  have lower := codimTwoSpace_singularDimension (e:=b+2) (hom.map ι) (by omega) (U.map P) rank vanish
  have impossible : b+2≤b+1 := by exact_mod_cast lower.trans (affineDim_le_of_dimAtMost small)
  omega

theorem fourPolar_ternaryResidueGraphs (b : ℕ) :
    ∃ D d p : ℕ, ∀ (k : Type) [Field k], p<ringChar k →
    ∀ (F : Poly k (3+(b+3))) (h : Vec k (3+(b+3))), F.IsHomogeneous 3 → polar F h≠0 →
      dimAtMost (singularCone (geometric F)) (b+1:ℕ) →
      dimAtMost (polarInfinity (geometric F) (algebraMap k (Alg k) ∘ h)) (b+3:ℕ) →
      ∃ W : Matrix (Fin (b+3)) (Fin 3) (Fin (D+1)),
        let L := (polarIntegerGraph k W).mulVecLin
        let G := linearPullback (polarGraphShear L) F
        let v := Fin.append (front h) (back h-L (front h))
        let f := freezeTrailing (0:Vec k (b+3)) G
        let q := freezeTrailing (0:Vec k (b+3)) (polar G v)
        f≠0 ∧ q≠0 ∧ singularCone (geometric f)⊆{0} ∧
        affineDim {x | eval x (geometric q)=0 ∧ eval x (geometric f)=0}=1 ∧
        singularCI ![geometric q,geometric f]⊆{0} ∧
        ∃ E : Poly (Alg k) (b+3), E≠0 ∧ E.totalDegree≤d ∧
        ∀ z : Vec k (b+3),eval (algebraMap k (Alg k) ∘ z) E≠0 →
        ∀ x v' : Vec (Alg k) 3,v'≠0 → ¬∀ t : Alg k,
          let y := Fin.append (x+t • v') (algebraMap k (Alg k) ∘ z)
          eval y (geometric G)=0 ∧ eval (y+algebraMap k (Alg k) ∘ v) (geometric G)=0 := by
  obtain ⟨D,p,select⟩ := polarResidue_goodIntegerGraph 2 (b+2) 0 (by decide)
  obtain ⟨d,lines⟩ := fourPolar_ternaryLineFreeOffsets
  refine ⟨D,d,max 3 p,?_⟩
  intro k _ char F h hom nonzero size infinity
  let ι := algebraMap k (Alg k)
  have high : 3<ringChar (Alg k) := ((le_max_left ..).trans_lt char).trans_eq (Algebra.ringChar_eq k (Alg k))
  have nz (i : ℕ) (pos : 0 < i) (le : i ≤ 3) : (i:Alg k)≠0 := fun zero ↦
    (le.trans_lt high).not_ge (Nat.le_of_dvd pos ((ringChar.spec (Alg k) i).mp zero))
  let : NeZero (2:Alg k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  have enlarged : dimAtMost (singularCone (geometric F)) (b+3:ℕ) :=
    dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost size).trans (by exact_mod_cast (show b+1≤b+3 by omega)))
  obtain ⟨W,nf,nq,smooth,dim,_,clean⟩ := select k ((le_max_right ..).trans_lt char) F h hom nonzero enlarged infinity
  let L := (polarIntegerGraph k W).mulVecLin
  let G := linearPullback (polarGraphShear L) F
  let v := Fin.append (front h) (back h-L (front h))
  let f := freezeTrailing (0:Vec k (b+3)) G
  let q := freezeTrailing (0:Vec k (b+3)) (polar G v)
  let I := fourPolarTernaryHead (Alg k) (b+3)
  have head (H : Poly k (3+(b+3))) : linearPullback I (geometric H)=geometric (freezeTrailing (0:Vec k (b+3)) H) := by
    rw [show geometric (freezeTrailing (0:Vec k (b+3)) H)=freezeTrailing (0:Vec (Alg k) (b+3)) (geometric H) from (freezeZeroBlock_map ι H).symm]
    exact MvPolynomial.funext (fun x ↦ (eval_linearPullback ..).trans (eval_freezeTrailing ..).symm)
  have qmap : polar (geometric G) (ι ∘ v)=geometric (polar G v) := by
    simp only [ι,geometric,polar,smul_eq_C_mul,pderiv_map,Function.comp_apply,map_sum,map_mul,map_C]
  have boundaryQ : linearPullback I (polar (geometric G) (ι ∘ v))=geometric q := qmap ▸ head _
  have dim' : affineDim {x | eval x (geometric q)=0 ∧ eval x (geometric f)=0}=1 := dim
  have clean' : singularCI ![geometric q,geometric f]⊆{0} := clean rfl
  obtain ⟨E,ne,deg,good⟩ := lines (Alg k) (b+3) (geometric G) (ι ∘ v)
    ((homogeneous_linearPullback _ hom).map _) (geometricShear_noSpace F hom size L)
    (by rw [←show I=fourPolarTernaryHead (Alg k) (b+3) from rfl,boundaryQ,head G];exact dimAtMost_of_affineDim_le _ dim'.le)
    (by rw [←show I=fourPolarTernaryHead (Alg k) (b+3) from rfl,boundaryQ,head G];exact clean')
  exact ⟨W,nf,nq,smooth,dim',clean',E,ne,deg,fun z hz ↦ good (ι ∘ z) hz⟩

end DimensionGrowth
