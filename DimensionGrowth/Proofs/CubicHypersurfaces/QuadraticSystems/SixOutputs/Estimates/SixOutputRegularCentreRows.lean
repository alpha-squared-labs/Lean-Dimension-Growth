/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureMixedSlices
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureMixedSlices
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonzeroCentreRows

/-! At a nonzero centre outside the exceptional direction of the split
six-output projection, each scalar pair leaves at most two original
points. The full endpoint incidence controls the codimension of the
parameters where the stronger, one-dimensional count can fail. -/
@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.PureMixedLine
variable {k : Type} [Field k]

def regular (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4) (u : Vec k 2)
    (p x : Vec k 4) (b r : k) : Prop :=
  b*r*(b+r)≠0 ∧ M.mapValue (x+(r/(b+r)) • p)≠0 ∧ binary (T.symm (x+(r/(b+r)) • p))∉k ∙ u

/-- Fixing the scalars fixes the output of the translated centre. Its two
possible lifts differ by sign in the original frame. -/
theorem regular_slice_card (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4)
    (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (vals : ∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x))
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1])
    (p : Vec k 4) (v : Vec k 6) (b r : k) :
    (matched {x | M.mapValue x≠0} M.mapValue p v (regular M T u p) b r).ncard≤2 := by
  let S := matched {x | M.mapValue x≠0} M.mapValue p v (regular M T u p) b r
  rcases S.eq_empty_or_nonempty with empty | ⟨y,hy⟩
  · change S.ncard≤2
    simp [empty]
  let a := r/(b+r)
  let c (x : Vec k 4) := x+a • p
  have ns : b+r≠0 := right_ne_zero_of_mul hy.1.2.1
  have val (x : Vec k 4) : M.mapValue x=A (baseLineQuadraticValue (T.symm x)) := by
    simpa only [T.apply_symm_apply] using vals (T.symm x)
  have sub : S⊆{y,-(c y)-a • p} := by
    intro x hx
    have eq := hx.2.trans hy.2.symm
    rw [pair_value M x p b r ns,pair_value M y p b r ns] at eq
    have level : M.mapValue (c x)=M.mapValue (c y) := smul_right_injective _ ns (add_right_cancel eq)
    rw [val,val] at level
    rcases SixOutputMovingLevels.parallelFibre_sign A u z ker _ _ hy.1.2.2.2 level with h|h
    · exact Or.inl (add_right_cancel (T.symm.injective h))
    · apply Or.inr
      apply eq_sub_of_add_eq
      exact T.symm.injective ((T.symm.map_neg (c y)) ▸ h)
  calc
    _ ≤ ({y,-(c y)-a • p} : Set _).ncard := Set.ncard_le_ncard sub
    _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)

variable [Fintype k]

private theorem regular_bounds (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (vals : ∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x))
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1])
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k 10) :
    let p := (e h).2
    let v := normalCovector e l
    let φ := algebraMap k (Alg k)
    let X := fullEndpointFiber M.geometricModel (extendVec φ p) (extendVec φ v)
    let G := scalarPiece ψ F {y | M.mapValue (e y).2≠0}
      (fun _ x b r ↦ regular M T u p (e x).2 b r) h l
    let q := residueSize k
    ‖G‖≤2*q^6 ∧ ‖G‖≤q^4*({s | geomGrid X s}.ncard:ℝ) := by
  intro p v φ X G q
  let U := {x | M.mapValue x≠0}
  let S := matched U M.mapValue p v (regular M T u p)
  let P (x : Vec k 4) (b r : k) := phase F h l b r (e.symm (0,x))
  let V (b r : k) := phaseSum ψ (S b r) (fun x ↦ P x b r)
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have norm : ‖G‖=q^4*‖∑ b : k,∑ r : k,V b r‖ := by
    change ‖scalarPiece ψ F {y | (e y).2∈U} (fun _ y b r ↦ regular M T u p (e y).2 b r) h l‖=_
    rw [reduced_trace F e M.mapValue (fun x ↦ eval x M.residual) U form h l _ nt,
      norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
    change q⁻¹^2*q^6*_ = q^4*_
    congr 1
    field_simp
  rw [norm]
  constructor
  · have bound (b r : k) : ‖V b r‖≤2 := (endpointPhaseSum_le_card ..).trans
        (by exact_mod_cast regular_slice_card M T A u z vals ker p v b r)
    have inner (b : k) : ‖∑ r : k,V b r‖≤q*2 := (norm_sum_le ..).trans
      ((Finset.sum_le_sum (fun r _ ↦ bound b r)).trans_eq (by simp [q,residueSize]))
    have whole : ‖∑ b : k,∑ r : k,V b r‖≤q*(q*2) := (norm_sum_le ..).trans
      ((Finset.sum_le_sum (fun b _ ↦ inner b)).trans_eq (by simp [q,residueSize]))
    exact (mul_le_mul_of_nonneg_left whole (by positivity)).trans_eq (by ring)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg qp.le _)
  let Z := {s : Vec k (4+2) | front s∈S (back s 0) (back s 1)}
  let g (s : Vec k (4+2)) := P (front s) (back s 0) (back s 1)
  have packed : (∑ b : k,∑ r : k,V b r)=phaseSum ψ Z g := by
    unfold phaseSum
    rw [←(scalarCentreEquiv (k:=k) (t:=4)).sum_comp,Fintype.sum_prod_type]
    have hd (x : Vec k 4) (v : Vec k 2) : front (Fin.append x v)=x := funext (Fin.append_left x v)
    simp only [Fintype.sum_prod_type,scalarCentreEquiv,Equiv.coe_fn_mk,Z,g,hd,back,Set.mem_ofPred_eq,
      Fin.append_right,Matrix.cons_val_zero,Matrix.cons_val_one]
    rfl
  rw [packed]
  apply (endpointPhaseSum_le_card ..).trans
  apply Nat.cast_le.mpr (Set.ncard_le_ncard ?_)
  intro s hs
  have mem : front s∈S (back s 0) (back s 1) := hs
  have val (x : Vec k 4) : M.geometricModel.mapValue (extendVec φ x)=extendVec φ (M.mapValue x) :=
    funext fun i ↦ (MvPolynomial.map_eval φ x (M.outputs i)).symm
  have add : extendVec φ (front s)+extendVec φ p=extendVec φ (front s+p) := by ext;simp [extendVec]
  constructor
  · change φ (back s 0)*φ (back s 1)*(φ (back s 0)+φ (back s 1))≠0
    rw [←map_add,←map_mul,←map_mul]
    exact (map_ne_zero φ).mpr mem.1.2.1
  · change (φ (back s 0)) • M.geometricModel.mapValue (extendVec φ (front s))+
      (φ (back s 1)) • M.geometricModel.mapValue (extendVec φ (front s)+extendVec φ p)= -extendVec φ v
    rw [add,val,val]
    funext i
    simpa only [extendVec,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,map_add,map_neg,map_mul]
      using congrArg φ (congrFun mem.2 i)

/-- Uniform nonzero-centre rows away from the mixed kernel direction.
Both supports are in the twenty original shift and dual coordinates. -/
theorem regular_rows :
    ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k]
      (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (M : NormalForms k 4 6)
      (T : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2),
      (∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x)) →
      A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1] →
      (∀ a x,eval (e.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      rows (fun d : Vec k (10+10) ↦ scalarPiece ψ F {y | M.mapValue (e y).2≠0}
        (fun _ x b r ↦ regular M T u (e (front d)).2 (e x).2 b r) (front d) (back d))
        [(5,0),(6,2)] B C := by
  obtain ⟨c,count⟩ := finiteFieldConstructible_count 28 6
  obtain ⟨b,cover⟩ := largeFibreCover 10 6 28 8 1
  let C := max 2 c
  refine ⟨C,21+b,(by dsimp [C];positivity),?_⟩
  intro k _ _ F e M T A u z vals ker form ψ nt
  let φ := algebraMap k (Alg k)
  let N := M.geometricModel
  obtain ⟨Y,cy,dy,large⟩ := cover (Alg k) _ (fullEndpointFamily_complexity N) (fullEndpointFamily_dimension N)
  let R := normalPair_twistFrame e
  let head := LinearMap.funLeft k k (Fin.castAdd 10 : Fin 10 → Fin 20)
  let L := head.comp R.toLinearMap
  let P := (L.toMatrix'.map φ).mulVecLin
  have onto := geometricQuotient_surjective L ((LinearMap.funLeft_surjective_of_injective k k _ (Fin.castAdd_injective 10 10)).comp R.surjective)
  let U (r : ℝ × ℕ) : Set (Vec (Alg k) 20) := if r.2=0 then Set.univ else P ⁻¹' Y
  refine ⟨U,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · let chart : Chart (Alg k) 20 := ⟨[],[]⟩
      have all : complexity (Set.univ : Set (Vec (Alg k) 20)) 21 :=
        ⟨by decide,[chart],by simp,by simp [chart,Chart.bounded],by simp [chart,Chart.carrier]⟩
      exact ⟨by simpa [U] using all.enlarge (Nat.le_add_right 21 b),Or.inr ⟨by decide,by simp [U,affineDim_univ]⟩⟩
    · have cod : codimAtLeast Y 2 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost dy⟩
      exact ⟨(complexity_linearPullback P cy).enlarge (by omega),codimAtLeast_surjectivePreimage P onto cod⟩
  intro d
  let h := (front d : Vec k 10)
  let l := (back d : Vec k 10)
  let p := (e h).2
  let v := normalCovector e l
  let y := Fin.append (extendVec φ p) (extendVec φ v)
  let X := fullEndpointFiber N (extendVec φ p) (extendVec φ v)
  have proj : P (extendVec φ d)=y := by
    rw [show P (extendVec φ d)=_ from geometricQuotient_extendVec L d]
    have source : L d=Fin.append p v := by
      change head (normalPair_twistFrame e d)=_
      rw [normalPair_twistFrame_apply]
      exact funext (Fin.append_left _ _)
    rw [source]
    change extendVec φ (Fin.append p v)=Fin.append (extendVec φ p) (extendVec φ v)
    funext i;cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  have fibre : {s | Fin.append y s∈fullEndpointFamily N}=X := by
    rw [fullEndpointFamily_fibre,show front y=extendVec φ p from funext (Fin.append_left _ _),
      show back y=extendVec φ v from funext (Fin.append_right _ _)]
  obtain ⟨whole,byCard⟩ := regular_bounds F e M T A u z vals ker form ψ nt h l
  let q := residueSize k
  have qp : 0≤q := Nat.cast_nonneg (Fintype.card k)
  by_cases small : dimAtMost X 1
  · refine ⟨(5,0),by simp,Set.mem_univ _,?_⟩
    have cx : complexity X 28 := fibre ▸ (fullEndpointFamily_complexity N).fibre y
    have size := (count k X 1 cx small).2
    simp only [pow_one] at size
    rw [Real.rpow_ofNat]
    exact byCard.trans ((mul_le_mul_of_nonneg_left size (pow_nonneg qp 4)).trans
      ((by ring : q^4*(c*q)=c*q^5).le.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg qp 5))))
  refine ⟨(6,2),by simp,?_,?_⟩
  · change P (extendVec φ d)∈Y
    rw [proj]
    apply large
    change ¬dimAtMost {s | Fin.append y s∈fullEndpointFamily N} (1:ℕ)
    rwa [fibre]
  · rw [Real.rpow_ofNat]
    exact whole.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg qp 6))

end DimensionGrowth.PureMixedLine
