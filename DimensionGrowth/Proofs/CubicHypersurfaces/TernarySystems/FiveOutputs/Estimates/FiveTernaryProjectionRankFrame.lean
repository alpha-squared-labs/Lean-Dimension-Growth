/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCentreSpecialization
import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalEndpointShear
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCentreBaseChange
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCentreFrameChange
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryRationalFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankThreeFrame
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOutputChange
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The projection rank descends in the rational polynomial frame.
The argument uses the actual coefficient matrix and all its minors
and applies uniformly to each rank of the centre. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

private theorem projectionRank_iff {k : Type} [Field k] (r : ℕ) (M : NormalForms k 3 5)
    (L : Vec k 6 →ₗ[k] Vec k 5) (c : Vec k 6) (sur : Function.Surjective L) (nz : c≠0)
    (ker : L.ker=k ∙ c) (val : ∀ x,L (sixTernarySquare x)=M.mapValue x) :
    ternaryProjectionRank r M ↔ (sixTernarySymmetric c).rank=r := by
  refine ⟨?_,fun rank ↦ ⟨L,c,sur,ker,val,rank⟩⟩
  rintro ⟨J,d,_,jk,jv,dr⟩
  have same : L=J := ternarySquare_grid_ext (RingHom.id k) L J (fun x ↦ (val _).trans (jv _).symm)
  have mem : c∈k ∙ d := jk ▸ (same ▸ (show c∈L.ker from ker ▸ Submodule.mem_span_singleton_self c))
  exact (rank_eq_of_span nz mem).trans dr

private theorem ternary_matrixRank_map {k E : Type} [Field k] [Field E] (φ : k →+* E) (M : Mat k 3) :
    (M.map φ).rank=M.rank := by
  have compare (r : ℕ) : r≤(M.map φ).rank ↔ r≤M.rank := by
    rw [flagFrame_rank_iff_minor,flagFrame_rank_iff_minor]
    have minor (a b : Fin r → Fin 3) : ((M.map φ).submatrix a b).det=φ ((M.submatrix a b).det) := (φ.map_det _).symm
    simp only [minor,map_ne_zero]
  exact le_antisymm ((compare _).mp le_rfl) ((compare _).mpr le_rfl)

/-- Arbitrary projection rank is detected after passage from a field
of definition to its algebraic closure. -/
theorem fiveTernary_projectionRank_baseChange (r : ℕ) {k : Type} [Field k] (H : NormalForms k 3 5)
    (M : NormalForms (Alg k) 3 5) (defn : ∀ i,M.outputs i=geometric (H.outputs i)) :
    ternaryProjectionRank r H ↔ ternaryProjectionRank r M := by
  let φ := algebraMap k (Alg k)
  obtain ⟨L,c,onto,nc,ker,values⟩ := fiveTernary_projectionCentre H
  obtain ⟨J,d,sur,nd,jker,read⟩ := fiveTernary_projectionCentre M
  rw [projectionRank_iff r H L c onto nc ker values,projectionRank_iff r M J d sur nd jker read]
  let U := (L.toMatrix'.map φ).mulVecLin
  have eqU : U=J := by
    apply ternarySquare_grid_ext φ
    intro x
    rw [read,ternarySquare_extend,show U (extendVec φ (sixTernarySquare x))=_ from geometricQuotient_extendVec L _,values]
    funext j
    change φ (eval x (H.outputs j))=eval _ (M.outputs j)
    rw [defn];exact MvPolynomial.map_eval φ x _
  let c' := extendVec φ c
  have nz : c'≠0 := by
    intro z
    apply nc
    exact funext (fun i ↦ (map_eq_zero φ).mp (congrFun z i))
  have inside : c'∈(Alg k) ∙ d := by
    rw [←jker,LinearMap.mem_ker,←eqU]
    have mc : L c=0 := (show c∈L.ker from ker ▸ Submodule.mem_span_singleton_self c)
    rw [show U c'=_ from geometricQuotient_extendVec L c,mc]
    ext i;simp [extendVec]
  rw [←rank_eq_of_span nz inside]
  have mat : sixTernarySymmetric c'=(sixTernarySymmetric c).map φ := rfl
  rw [mat,ternary_matrixRank_map]

variable {k : Type} [Field k]

/-- Source and output coordinate changes preserve the projection rank. -/
theorem fiveTernary_projectionRank_change (r : ℕ) (M N : NormalForms k 3 5)
    (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5)
    (values : ∀ x,N.mapValue x=T (M.mapValue (S x))) (rank : ternaryProjectionRank r M) :
    ternaryProjectionRank r N := by
  obtain ⟨L,c,onto,ker,read,full⟩ := rank
  obtain ⟨E,square,preserve⟩ := squareChange S
  let J := T.toLinearMap.comp (L.comp E.toLinearMap)
  have jc : L c=0 := (show c∈L.ker from ker ▸ Submodule.mem_span_singleton_self c)
  refine ⟨J,E.symm c,T.surjective.comp (onto.comp E.surjective),?_,?_,?_⟩
  · ext z
    change T (L (E z))=0 ↔ z∈k ∙ E.symm c
    rw [T.map_eq_zero_iff,Submodule.mem_span_singleton]
    constructor
    · intro h
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (ker ▸ (show E z∈L.ker from h))
      exact ⟨a,E.injective (by rw [map_smul,E.apply_symm_apply,ha])⟩
    · rintro ⟨a,rfl⟩
      rw [map_smul,E.apply_symm_apply,map_smul,jc,smul_zero]
  · intro x
    change T (L (E (sixTernarySquare x)))=N.mapValue x
    rw [square,read,values]
  · simpa only [E.apply_symm_apply] using (preserve (E.symm c)).symm.trans (by rwa [E.apply_symm_apply])

/-- The rank of a geometric presentation descends with its five
quadrics and their adapted eight-coordinate frame. -/
theorem fiveTernary_projectionRank_frameOfModel (r : ℕ) [IsGalois k (Alg k)] [NeZero (2:k)] (F : Poly k 8)
    (hom : F.IsHomogeneous 3) (M : NormalForms (Alg k) 3 5)
    (present : M.hasModel (geometric F)) (full : ternaryProjectionRank r M) :
    ∃ (e : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3)) (H : NormalForms k 3 5) (N : NormalForms (Alg k) 3 5),
      ternaryProjectionRank r H ∧ ternaryProjectionRank r N ∧
      (∀ i,N.outputs i=geometric (H.outputs i)) ∧ N.residual=geometric H.residual ∧
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) ∧
      (M.residual=0 → ∃ B : Vec k 3 →ₗ[k] Vec k 5, ∀ x,eval x H.residual=dot (B x) (H.mapValue x)) := by
  let K := Alg k
  let φ := algebraMap k K
  obtain ⟨L,onto,val⟩ := present
  have dims : finrank K (Vec K 8)=finrank K (Vec K 5 × Vec K 3) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k (5+3) 5 3 :=
    ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,val⟩
  have two : (2:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))
  obtain ⟨e,dirs⟩ := fullRationalEndpointFrame E (fiveTernary_freePlane_descends E (by decide) two M.independent)
  obtain ⟨A,S,free,transverse⟩ := fullRationalEndpointBlocks E e dirs
  obtain ⟨_,h,g,_,form,agree⟩ := rationalEndpointDirections_model E e dirs
  let A₀ := A.toLinearMap.toMatrix'
  let S₀ := S.toLinearMap.toMatrix'
  have reg {r : ℕ} (T : Vec K r ≃ₗ[K] Vec K r) : IsUnit T.toLinearMap.toMatrix'.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp (fun u v eq ↦
      T.injective (by simpa only [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using eq)))
  obtain ⟨N',_,values,_⟩ := M.changeBlocks A₀ 0 S₀ (reg A) (reg S)
  let Q := N'.outputs
  have homQ : ∀ i,(Q i).IsHomogeneous 2 := N'.quadratic
  have indQ : LinearIndependent K Q := N'.independent
  have extAxis (i : Fin 5) : extendVec φ (Pi.single i (1:k))=Pi.single i 1 := by
    funext j;simp [extendVec,Pi.single_apply,apply_ite]
  have lift (x : Vec k 3) (i : Fin 5) : φ (h x i)=eval (extendVec φ x) (Q i) := by
    have ha := free (Pi.single i 1)
    rw [extAxis] at ha
    have hb := transverse x
    have eq := agree x i
    change φ (h x i)=dot (E.frame (extendVec φ (e.symm (Pi.single i 1,0)))).1
      (fun j ↦ eval (E.frame (extendVec φ (e.symm (0,x)))).2 (M.outputs j)) at eq
    rw [ha,hb] at eq
    rw [eq]
    change dot (A (Pi.single i 1)) (M.mapValue (S (extendVec φ x)))=N'.mapValue (extendVec φ x) i
    rw [values]
    simp only [S₀,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap]
    rfl
  let q (i) := readTernaryQuadratic (fun x ↦ h x i)
  have over (i) : geometric (q i)=Q i := readTernaryQuadratic_geometric _ _ (homQ i) (fun x ↦ lift x i)
  have ind : LinearIndependent k q := by
    rw [Fintype.linearIndependent_iff] at indQ ⊢
    intro c zer i
    apply φ.injective
    rw [map_zero]
    apply indQ (fun j ↦ φ (c j)) _ i
    simpa only [←over,smul_eq_C_mul,map_sum,map_mul,map_C,geometric,map_zero,φ] using congrArg (map φ) zer
  let R := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k 5) (Vec k 3))
  let G := linearPullback R F
  have cubic : G.IsHomogeneous 3 := homogeneous_linearPullback R hom
  let H : NormalForms k 3 5 := ⟨q,fun _ ↦ readTernaryQuadratic_hom _,ind,G,cubic⟩
  let N : NormalForms K 3 5 := ⟨Q,homQ,indQ,geometric G,cubic.map φ⟩
  have regA : IsUnit A₀ᵀ := (Matrix.isUnit_transpose A₀).mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (reg A))
  let T := LinearEquiv.ofBijective A₀ᵀ.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr regA,Matrix.mulVec_surjective_iff_isUnit.mpr regA⟩
  have invariant : ternaryProjectionRank r N' := fiveTernary_projectionRank_change r M N' S T (fun x ↦ by
    change N'.mapValue x=A₀ᵀ*ᵥM.mapValue (S x)
    simpa only [S₀,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using values x) full
  have gm : ternaryProjectionRank r N := invariant
  have out (i) : N.outputs i=geometric (H.outputs i) := (over i).symm
  have v (x) : H.mapValue x=h x := funext fun i ↦ φ.injective ((MvPolynomial.map_eval φ x (q i)).trans
    ((congrArg (eval _) (over i)).trans (lift x i).symm))
  have resid (x) : eval x H.residual=g x := by
    rw [show H.residual=linearPullback R F from rfl,eval_linearPullback]
    change eval (e.symm (0,x)) F=g x
    simpa only [show dot (0:Vec k 5) (h x)=0 from zero_dotProduct _,zero_add] using form 0 x
  refine ⟨e,H,N,(fiveTernary_projectionRank_baseChange r H N out).mpr gm,gm,out,rfl,?_,?_⟩
  · intro a x
    rw [v,resid]
    exact form a x
  · intro pure
    obtain ⟨B,shear⟩ := endpointPure_rationalShear E pure e A h g
      (fun x ↦ by simpa only [show dot (0:Vec k 5) (h x)=0 from zero_dotProduct _,zero_add] using form 0 x)
      (fun x i ↦ by
        have fe := free (Pi.single i 1)
        rw [extAxis] at fe
        exact (agree x i).trans (congrArg (fun z ↦ dot z.1 _) fe))
    exact ⟨B,fun x ↦ by rw [v,resid,shear]⟩

/-- The rank of a geometric presentation descends with its five
quadrics and their adapted eight-coordinate frame. -/
theorem fiveTernary_projectionRank_rationalFrame (r : ℕ) [IsGalois k (Alg k)] [NeZero (2:k)] (F : Poly k 8)
    (hom : F.IsHomogeneous 3) (geom : geomNormal F 3 5 (ternaryProjectionRank r)) :
    ∃ (e : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3)) (H : NormalForms k 3 5) (N : NormalForms (Alg k) 3 5),
      ternaryProjectionRank r H ∧ ternaryProjectionRank r N ∧
      (∀ i,N.outputs i=geometric (H.outputs i)) ∧ N.residual=geometric H.residual ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  obtain ⟨M,present,rank⟩ := geom
  obtain ⟨e,H,N,h,n,defn,res,form,_⟩ := fiveTernary_projectionRank_frameOfModel r F hom M present rank
  exact ⟨e,H,N,h,n,defn,res,form⟩

end DimensionGrowth

