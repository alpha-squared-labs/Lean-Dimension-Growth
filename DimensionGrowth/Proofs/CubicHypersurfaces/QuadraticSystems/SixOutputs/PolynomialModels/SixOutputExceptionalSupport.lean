/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputExceptionalScalars
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreSupport
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryProjective

/-! The joint exceptional supports in the four displacement and six normal
frequency coordinates. Each fixed output plane cuts the displacement
by a nonzero quadric because all six quadratic outputs are independent. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.PureMixedLine

variable {k : Type} [Field k]

private theorem plane_polynomials [IsAlgClosed k] (W : Submodule k (Vec k 6)) (rk : finrank k W≤2) :
    ∃ Q : Fin 6 → Poly k 2,(∀ i,(Q i).IsHomogeneous 2) ∧
      ∀ w∈W,∃ z : Vec k 2,(fun i ↦ eval z (Q i))=w := by
  let B := (finBasis k W).equivFun.symm
  let R := LinearMap.funLeft k k (Fin.castLE rk)
  let L := W.subtype.comp (B.toLinearMap.comp R)
  have onto : Function.Surjective R := LinearMap.funLeft_surjective_of_injective k k _ (Fin.castLE_injective rk)
  let Q (i : Fin 6) : Poly k 2 := C (L.toMatrix' i 0)*X 0^2+C (L.toMatrix' i 1)*X 1^2
  refine ⟨Q,fun i ↦ ((isHomogeneous_X_pow (R:=k) 0 2).C_mul _).add ((isHomogeneous_X_pow (R:=k) 1 2).C_mul _),?_⟩
  intro w hw
  obtain ⟨a,ha⟩ := onto (B.symm ⟨w,hw⟩)
  have val : L a=w := congrArg Subtype.val ((congrArg B ha).trans (B.apply_symm_apply _))
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a 0) (by decide : 0<2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (a 1) (by decide : 0<2)
  refine ⟨![x,y],?_⟩
  rw [←val,←L.toMatrix'_mulVec]
  funext i
  simp [Q,mulVec,dotProduct,Fin.sum_univ_two,hx,hy]

private theorem plane_equation (M : NormalForms k 4 6) (W : Submodule k (Vec k 6)) (rk : finrank k W≤2) :
    ∃ Q : Poly k 4,Q.IsHomogeneous 2 ∧ Q≠0 ∧ ∀ p,M.mapValue p∈W → eval p Q=0 := by
  have proper : W<⊤ := lt_top_iff_ne_top.mpr (by rintro rfl;simp at rk)
  obtain ⟨l,non,van⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top proper inferInstance
  let c := (dotProductEquiv k (Fin 6)).symm l
  let Q := ∑ i,c i • M.outputs i
  have hom : Q.IsHomogeneous 2 := (homogeneousSubmodule (Fin 4) k 2).sum_mem fun i _ ↦
    (homogeneousSubmodule (Fin 4) k 2).smul_mem _ (M.quadratic i)
  refine ⟨Q,hom,fun zero ↦ non ?_,fun p hp ↦ ?_⟩
  · have cz : c=0 := funext (Fintype.linearIndependent_iff.mp M.independent c zero)
    exact (dotProductEquiv k (Fin 6)).symm.injective (cz.trans (map_zero _).symm)
  · have hit : l (M.mapValue p)∈W.map l := ⟨_,hp,rfl⟩
    rw [van,Submodule.mem_bot] at hit
    have evalQ : eval p Q=dot c (M.mapValue p) := by simp [Q,dot,smul_eq_C_mul,NormalForms.mapValue]
    exact evalQ.trans ((DFunLike.congr_fun ((dotProductEquiv k (Fin 6)).apply_symm_apply l) _).trans hit)

/-- Uniform bounded-complexity supports on the parameter base, of
codimensions three and five, for every plane of dimension at most two. -/
theorem exceptional_plane_supports :
    ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 6)
      (W : Submodule k (Vec k 6)),finrank k W≤2 →
      ∃ S T : Set (Vec k (4+6)),complexity S b ∧ codimAtLeast S 3 ∧ complexity T b ∧ codimAtLeast T 5 ∧
        (∀ p v,v∈W⊔(k ∙ M.mapValue p) → Fin.append p v∈S) ∧
        (∀ p v,M.mapValue p∈W → v∈W → Fin.append p v∈T) := by
  obtain ⟨b,support⟩ := quadricZeroCentre_jointSupport_bounds 4 6 2 (by decide)
  refine ⟨max b (17+24+17*24),?_⟩
  intro k _ _ M W rk
  obtain ⟨Q,hom,fills⟩ := plane_polynomials W rk
  obtain ⟨sc,sd⟩ := support k M.outputs Q (fun i ↦ (M.quadratic i).totalDegree_le) hom
  obtain ⟨G,quad,nz,van⟩ := plane_equation M W rk
  let Z := {p : Vec k 4 | eval p G=0}
  let T := {x : Vec k (4+6) | front x∈Z ∧ back x∈W}
  let H := LinearMap.funLeft k k (Fin.castAdd 6 : Fin 4 → Fin (4+6))
  let V := LinearMap.funLeft k k (Fin.natAdd 4 : Fin 6 → Fin (4+6))
  let chart : Chart k 4 := ⟨[G],[]⟩
  have cz : complexity Z 7 := by
    change complexity {p | eval p G=0} 7
    rw [show {p | eval p G=0}=chart.carrier by ext; simp [chart,Chart.carrier]]
    exact Chart.complexity_carrier (b:=2) (by simp [chart,Chart.bounded,quad.totalDegree_le])
  have ct : complexity T (17+24+17*24) :=
    (complexity_linearPullback H cz).inter (complexity_linearPullback V (quadricZeroCentre_linearSpace_complexity W))
  have dt := incidence_dimension_over_head (a:=3) (d:=2) T ct Z (hypersurface_dimAtMost nz)
    (fun _ h ↦ h.1) (fun p ↦ dimAtMost_of_affineDim_le _
      ((affineDim_mono (show {v | Fin.append p v∈T}⊆(W:Set _) from fun v hv ↦
        (show back (Fin.append p v)=v from funext (Fin.append_right p v)) ▸ hv.2)).trans
      (by rw [subspace_affineDim];exact_mod_cast rk)))
  refine ⟨_,T,sc.enlarge (le_max_left ..),sd,ct.enlarge (le_max_right ..),Or.inr ⟨by decide,affineDim_le_of_dimAtMost dt⟩,?_,?_⟩
  · intro p v hv
    obtain ⟨w,hw,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨z,hz⟩ := fills (-w) (W.neg_mem hw)
    refine ⟨p,-s,z,congrArg (Fin.append p) ?_⟩
    change w+s • M.mapValue p= -((-s) • M.mapValue p+(fun i ↦ eval z (Q i)))
    rw [hz,neg_smul];abel
  · intro p v hp hv
    change front (Fin.append p v)∈Z ∧ back (Fin.append p v)∈W
    rw [show front (Fin.append p v)=p from funext (Fin.append_left p v),
      show back (Fin.append p v)=v from funext (Fin.append_right p v)]
    exact ⟨van p hp,hv⟩

/-- The exceptional nonzero centres of a split pure mixed kernel with
nonzero cubic or quadratic line coefficient satisfy three admissible rows on the twenty
original parameters, including both endpoint masks and all scalar sums. -/
theorem exceptional_oscillatory_rows :
    ∃ bound,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10) (_ : F.IsHomogeneous 3) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
      (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6)
      (u z : Vec k 2) (g : Vec k 10), z≠0 → 2<Fintype.card k →
      (∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x)) →
      A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1] →
      (∀ a x,eval (e.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual) →
      (e g).2=T (baseLineCoordinates k z) →
      (eval g F≠0 ∨ ∀ w : Vec k 10, M.mapValue (e w).2 ≠ 0 →
        binary (T.symm (e w).2) ∈ k ∙ u → w ⬝ᵥ gradientAt F g ≠ 0) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ringChar k≠3 →
      rows (fun d : Vec k (10+10) ↦ scalarPiece ψ F {y | M.mapValue (e y).2≠0}
        (fun _ x b r ↦ exceptional M T u (e (front d)).2 (e x).2 b r) (front d) (back d))
        [(0,0),(6,3),(13/2,5)] bound 4 := by
  obtain ⟨B,support⟩ := exceptional_plane_supports
  refine ⟨21+B,?_⟩
  intro k _ _ _ _ F hom e M T A u z g nz size vals ker form axis non ψ nt odd p3
  obtain ⟨W,rk,amp⟩ := exceptional_offPlane_bound (n:=10) M T A u z nz size vals ker
  let K := Alg k
  let φ := algebraMap k K
  let E := planeFieldExtension K W
  obtain ⟨S,D,sc,sd,dc,dd,small,big⟩ := support K M.geometricModel E ((planeFieldExtension_finrank W).trans_le rk)
  let R := normalPair_twistFrame e
  let head := LinearMap.funLeft k k (Fin.castAdd 10 : Fin 10 → Fin (10+10))
  let L := head.comp R.toLinearMap
  let P := (L.toMatrix'.map φ).mulVecLin
  have onto := geometricQuotient_surjective L ((LinearMap.funLeft_surjective_of_injective k k _ (Fin.castAdd_injective 10 10)).comp R.surjective)
  let U (r : ℝ × ℕ) : Set (Vec K 20) := if r.2=0 then Set.univ else if r.2=3 then P ⁻¹' S else P ⁻¹' D
  refine ⟨U,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · let chart : Chart K 20 := ⟨[],[]⟩
      have all : complexity (Set.univ : Set (Vec K 20)) 21 :=
        ⟨by decide,[chart],by simp,by simp [chart,Chart.bounded],by simp [chart,Chart.carrier]⟩
      exact ⟨by simpa [U] using all.enlarge (Nat.le_add_right 21 B),Or.inr ⟨by decide,by simp [U,affineDim_univ]⟩⟩
    · exact ⟨(complexity_linearPullback P sc).enlarge (by omega),codimAtLeast_surjectivePreimage P onto sd⟩
    · exact ⟨(complexity_linearPullback P dc).enlarge (by omega),codimAtLeast_surjectivePreimage P onto dd⟩
  intro d
  let h := (front d : Vec k 10)
  let l := (back d : Vec k 10)
  let p := (e h).2
  let v := normalCovector e l
  let G := scalarPiece ψ F {y | M.mapValue (e y).2≠0} (fun _ x b r ↦ exceptional M T u p (e x).2 b r) h l
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have proj : P (extendVec φ d)=Fin.append (extendVec φ p) (extendVec φ v) := by
    rw [show P (extendVec φ d)=_ from geometricQuotient_extendVec L d]
    have source : L d=Fin.append p v := by
      change head (normalPair_twistFrame e d)=_
      rw [normalPair_twistFrame_apply]
      exact funext (Fin.append_left _ _)
    rw [source]
    funext i
    change Fin (4+6) at i
    cases i using Fin.addCases <;> simp [extendVec,φ,K,-Fin.natAdd_eq_addNat]
  have output : M.geometricModel.mapValue (extendVec φ p)=extendVec φ (M.mapValue p) :=
    funext fun i ↦ (MvPolynomial.map_eval φ p (M.outputs i)).symm
  have into (w : Vec k 6) (hw : w∈W) : extendVec φ w∈E := by
    change w∈planeFieldPoints k (planeFieldExtension K W)
    rw [planeFieldPoints_extension];exact hw
  obtain ⟨van,bound⟩ := amp F e form ψ nt h l
  by_cases within : v∈W⊔(k ∙ M.mapValue p)
  swap
  · refine ⟨(0,0),by simp,by simp [U],?_⟩
    change ‖G‖≤4*q^(0:ℝ)
    rw [show G=0 from van within,norm_zero,Real.rpow_zero];norm_num
  by_cases both : M.mapValue p∈W ∧ v∈W
  · refine ⟨(13/2,5),by simp,?_,?_⟩
    · change P (extendVec φ d)∈D
      rw [proj]
      exact big _ _ (output ▸ into _ both.1) (into _ both.2)
    · have limit := non.elim
        (fun cubic ↦ exceptional_cubic_bound F hom e M T A u z vals ker form g axis cubic ψ nt odd p3 h l)
        (fun polar ↦ exceptional_quadratic_bound F hom e M T A u z vals ker form g axis polar ψ nt odd p3 h l)
      change ‖G‖≤4*q^((13:ℝ)/2)
      rw [show (13:ℝ)/2=6+(1/2:ℝ) by norm_num,Real.rpow_add qp,←Real.sqrt_eq_rpow]
      simpa [mul_assoc,G,q] using limit
  refine ⟨(6,3),by simp,?_,?_⟩
  · change P (extendVec φ d)∈S
    rw [proj]
    apply small
    obtain ⟨w,hw,y,hy,eq⟩ := Submodule.mem_sup.mp within
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hy
    have mapped : extendVec φ v=extendVec φ w+φ s • extendVec φ (M.mapValue p) := by
      rw [←eq,←hs];funext i;simp [extendVec]
    rw [output,mapped]
    exact Submodule.add_mem_sup (into _ hw) (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
  · have outside : M.mapValue p∉W ∨ v∉W := not_and_or.mp both
    change ‖G‖≤4*q^(6:ℝ)
    rw [Real.rpow_ofNat]
    exact (bound outside).trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg qp.le _))

/-- The exceptional nonzero centres of a split pure mixed kernel with
nonzero cubic restriction satisfy three admissible rows on the twenty
original parameters, including both endpoint masks and all scalar sums. -/
theorem exceptional_cubic_rows :
    ∃ bound,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10) (_ : F.IsHomogeneous 3) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
      (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6)
      (u z : Vec k 2) (g : Vec k 10), z≠0 → 2<Fintype.card k →
      (∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x)) →
      A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1] →
      (∀ a x,eval (e.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual) →
      (e g).2=T (baseLineCoordinates k z) → eval g F≠0 →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ringChar k≠3 →
      rows (fun d : Vec k (10+10) ↦ scalarPiece ψ F {y | M.mapValue (e y).2≠0}
        (fun _ x b r ↦ exceptional M T u (e (front d)).2 (e x).2 b r) (front d) (back d))
        [(0,0),(6,3),(13/2,5)] bound 4 := by
  obtain ⟨B,estimate⟩ := exceptional_oscillatory_rows
  refine ⟨B,?_⟩
  intro k _ _ _ _ F hom e M T A u z g nz size vals ker form axis cubic
  exact estimate k F hom e M T A u z g nz size vals ker form axis (Or.inl cubic)

end DimensionGrowth.PureMixedLine
