/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoPlane
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel

/-! Veronese lifts for the rational diagonal-pencil presentation. The
distinguished source plane is z=0. If the last output frequency is
nonzero, the determinant polynomial has a nonzero quadratic term. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

private def diagProjection (κ : k) : Vec k 6 →ₗ[k] Vec k 5 where
  toFun u := ![u 0+κ*u 3,u 1,u 2,u 4,u 5]
  map_add' x y := by funext i; fin_cases i <;> simp; ring
  map_smul' s x := by funext i; fin_cases i <;> simp; ring

private def diagCentre (κ : k) : Vec k 6 := ![-κ,0,0,1,0,0]
private def diagLift (v : Vec k 5) : Vec k 6 := ![v 0,v 1,v 2,0,v 3,v 4]

private theorem diagLift_read (κ : k) (v : Vec k 5) : diagProjection κ (diagLift v)=v := by
  funext i; fin_cases i <;> simp [diagProjection,diagLift]

private theorem diagProjection_kernel (κ : k) : (diagProjection κ).ker=k ∙ diagCentre κ := by
  ext u
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  constructor
  · intro h
    have a : u 0+κ*u 3=0 := congrFun h 0
    refine ⟨u 3,funext fun i ↦ ?_⟩
    fin_cases i
    · change u 3*(-κ)=u 0
      linear_combination -a
    · simpa [diagCentre,diagProjection] using (congrFun h 1).symm
    · simpa [diagCentre,diagProjection] using (congrFun h 2).symm
    · simp [diagCentre]
    · simpa [diagCentre,diagProjection] using (congrFun h 3).symm
    · simpa [diagCentre,diagProjection] using (congrFun h 4).symm
  · rintro ⟨s,rfl⟩
    rw [map_smul]
    have eq : diagProjection κ (diagCentre κ)=0 := by funext i; fin_cases i <;> simp [diagProjection,diagCentre]
    rw [eq,smul_zero]

private theorem diagProjection_values (κ : k) (x : Vec k 3) :
    diagProjection κ (sixTernarySquare x)=ternaryRankTwoValue κ x := by
  funext i; fin_cases i <;> simp [diagProjection,sixTernarySquare,ternaryRankTwoValue,pow_two]

private def diagOutputs (κ : k) : Fin 5 → Poly k 3 :=
  let F := (squareNormalForms k).outputs
  ![F 0+C κ*F 3,F 1,F 2,F 4,F 5]

private theorem diagOutputs_eval (κ : k) (x : Vec k 3) (i : Fin 5) :
    eval x (diagOutputs κ i)=ternaryRankTwoValue κ x i := by
  have Q (j) : eval x ((squareNormalForms k).outputs j)=sixTernarySquare x j := square_eval x j
  fin_cases i <;> simp [diagOutputs,Q,ternaryRankTwoValue,sixTernarySquare,pow_two]

private def diagForms (κ : k) (G : Poly k 3) (hom : G.IsHomogeneous 3) : NormalForms k 3 5 where
  outputs := diagOutputs κ
  quadratic i := by
    let Q := squareNormalForms k
    fin_cases i
    · exact (Q.quadratic 0).add ((Q.quadratic 3).C_mul _)
    · exact Q.quadratic 1
    · exact Q.quadratic 2
    · exact Q.quadratic 4
    · exact Q.quadratic 5
  independent := Fintype.linearIndependent_iff.mpr (fun a h ↦ by
    have ev (x : Vec k 3) := congrArg (eval x) h
    simp only [map_sum,smul_eq_C_mul,map_mul,eval_C,diagOutputs_eval,map_zero] at ev
    have coeffs (x : Vec k 3) := ev x
    have h₀ : a 0=0 := by simpa [ternaryRankTwoValue,Fin.sum_univ_succ] using coeffs ![1,0,0]
    have h₄ : a 4=0 := by simpa [ternaryRankTwoValue,Fin.sum_univ_succ] using coeffs ![0,0,1]
    have h₁ : a 1=0 := by simpa [ternaryRankTwoValue,Fin.sum_univ_succ,h₀] using coeffs ![1,1,0]
    have h₂ : a 2=0 := by simpa [ternaryRankTwoValue,Fin.sum_univ_succ,h₀,h₄] using coeffs ![1,0,1]
    have h₃ : a 3=0 := by simpa [ternaryRankTwoValue,Fin.sum_univ_succ,h₀,h₄] using coeffs ![0,1,1]
    intro i; fin_cases i <;> assumption)
  residual := G
  cubic := hom

private theorem diagCentre_matrix (κ : k) : sixTernarySymmetric (diagCentre κ)=diagonal ![-κ,1,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagCentre,sixTernarySymmetric,sixTernaryEntryIndex]

private theorem diagCentre_rank (κ : k) (nk : κ≠0) : (sixTernarySymmetric (diagCentre κ)).rank=2 := by
  rw [diagCentre_matrix,rank_diagonal,Fintype.card_subtype]
  have member : (Finset.univ.filter fun i : Fin 3 ↦ ![-κ,1,0] i≠0)={0,1} := by
    ext i; fin_cases i <;> simp [nk]
  simp [member]

/-- The actual determinant pencil in the rational diagonal coordinates. -/
def ternaryRankTwoPencil (κ : k) (v : Vec k 5) : Polynomial k :=
  ternaryPencilDet ![v 0,v 1,v 2,0,v 3,v 4] ![-κ,0,0,1,0,0]

theorem ternaryRankTwoPencil_formula (κ : k) (v : Vec k 5) :
    ternaryRankTwoPencil κ v=
      Polynomial.C (-κ*v 4)*Polynomial.X^2+
      Polynomial.C (v 0*v 4+κ*v 3^2-v 2^2)*Polynomial.X+
      Polynomial.C (2*v 1*v 2*v 3-v 0*v 3^2-v 1^2*v 4) := by
  simp [ternaryRankTwoPencil,ternaryPencilDet,Matrix.det_fin_three,sixTernarySymmetric,sixTernaryEntryIndex]
  rw [show Polynomial.C (2:k)=(2:Polynomial k) from map_ofNat _ 2]
  ring

/-- These three equations cut out the pencils wholly contained in the
determinantal cubic. They are defined on the original finite field. -/
theorem ternaryRankTwoPencil_zero (κ : k) (nk : κ≠0) (v : Vec k 5) :
    ternaryRankTwoPencil κ v=0 ↔ v 4=0 ∧ v 2^2=κ*v 3^2 ∧ v 3*(2*v 1*v 2-v 0*v 3)=0 := by
  rw [ternaryRankTwoPencil_formula]
  constructor
  · intro zero
    have coeffs (a b c : k) (z : Polynomial.C a*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c=0) :
        a=0 ∧ b=0 ∧ c=0 := by
      have coeff (i : ℕ) := congrArg (fun T : Polynomial k ↦ T.coeff i) z
      refine ⟨?_,?_,?_⟩
      · simpa [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C] using coeff 2
      · simpa [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C] using coeff 1
      · simpa [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C] using coeff 0
    obtain ⟨e₂,e₁,e₀⟩ := coeffs _ _ _ zero
    have last := (mul_eq_zero.mp e₂).resolve_left (neg_ne_zero.mpr nk)
    simp only [last,mul_zero,zero_add,sub_zero] at e₁ e₀
    exact ⟨last,(sub_eq_zero.mp e₁).symm,by linear_combination e₀⟩
  · rintro ⟨last,sq,linear⟩
    have z : 2*v 1*v 2*v 3-v 0*v 3^2=0 := by linear_combination linear
    simp [last,sq,z]

/-- If κ is a nonsquare the distinguished binary output plane is the
entire rational locus of wholly singular determinant pencils. -/
theorem ternaryRankTwoPencil_nonsplit (κ : k) (ns : ¬IsSquare κ) (v : Vec k 5) :
    ternaryRankTwoPencil κ v=0 ↔ v 2=0 ∧ v 3=0 ∧ v 4=0 := by
  have nk : κ≠0 := fun z ↦ ns (z ▸ IsSquare.zero)
  rw [ternaryRankTwoPencil_zero κ nk]
  constructor
  · rintro ⟨last,sq,_⟩
    have zero : v 3=0 := by
      by_contra n
      apply ns
      refine ⟨v 2/v 3,?_⟩
      field_simp
      linear_combination -sq
    exact ⟨by simpa [zero] using sq,zero,last⟩
  · rintro ⟨x,y,z⟩
    simp [x,y,z]

/-- For a split parameter the wholly singular pencils form exactly
three rational output planes. The first is the distinguished plane. -/
theorem ternaryRankTwoPencil_split (γ : k) (unit : γ≠0) (v : Vec k 5) :
    ternaryRankTwoPencil (γ^2) v=0 ↔ v 4=0 ∧
      ((v 2=0 ∧ v 3=0) ∨ ∃ t : k,(t=γ ∨ t= -γ) ∧ v 2=t*v 3 ∧ v 0=2*t*v 1) := by
  rw [ternaryRankTwoPencil_zero _ (pow_ne_zero _ unit)]
  constructor
  · rintro ⟨last,sq,linear⟩
    refine ⟨last,?_⟩
    by_cases zero : v 3=0
    · exact Or.inl ⟨by simpa [zero] using sq,zero⟩
    have eq : v 2=γ*v 3 ∨ v 2= -(γ*v 3) := sq_eq_sq_iff_eq_or_eq_neg.mp (sq.trans (mul_pow ..).symm)
    obtain ⟨t,sign,which⟩ : ∃ t : k,(t=γ ∨ t= -γ) ∧ v 2=t*v 3 := by
      rcases eq with plus|minus
      · exact ⟨γ,Or.inl rfl,plus⟩
      · exact ⟨-γ,Or.inr rfl,by rwa [neg_mul]⟩
    have l := (mul_eq_zero.mp linear).resolve_left zero
    exact Or.inr ⟨t,sign,which,mul_right_cancel₀ zero (by rw [which] at l; linear_combination -l)⟩
  · rintro ⟨last,h⟩
    refine ⟨last,?_⟩
    rcases h with ⟨a,b⟩|⟨t,h,eq,eq'⟩
    · simp [a,b]
    rcases h with rfl|rfl <;> rw [eq,eq'] <;> constructor <;> ring

private theorem diagPencil_regular (κ : k) (nk : κ≠0) (v : Vec k 5) (last : v 4≠0) :
    ternaryPencilDet (diagLift v) (diagCentre κ)≠0 := by
  exact fun zero ↦ last ((ternaryRankTwoPencil_zero κ nk v).mp zero).1

/-- In the rational diagonal frame the original five-output sum is O(q)
outside the binary source/output plane, away from the two simultaneous
phase zeros. -/
theorem fiveTernary_diagonal_offPlaneBound :
    ∃ A : ℝ,0<A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (κ : k),κ≠0 →
      ∀ (G : Poly k 3),G.IsHomogeneous 3 → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ∀ (c : Vec k 5) (p : Vec k 3) (v : Vec k 5) (w : Vec k 3),
      (p 2≠0 ∨ v 2≠0 ∨ v 3≠0 ∨ v 4≠0) →
      (dot c (ternaryRankTwoValue κ p)+eval p G≠0 ∨ dot c v+dot w p≠0) →
      ‖ternaryScalarFibreSum ψ (ternaryRankTwoValue κ) G c p v w‖≤A*residueSize k := by
  obtain ⟨A,a,transfer⟩ := fiveTernary_finiteLifts_scalarBound
  refine ⟨3*A,by positivity,?_⟩
  intro k _ _ _ κ nk G hom ψ nt c p v w outside off
  let H := diagForms κ G hom
  have model (x) : H.mapValue x=ternaryRankTwoValue κ x := funext (diagOutputs_eval κ x)
  have modelMap : H.mapValue=ternaryRankTwoValue κ := funext model
  have residual : H.residual=G := rfl
  let L := diagProjection κ
  let u := diagLift v
  let c₀ := diagCentre κ
  have ker := diagProjection_kernel κ
  have rank := diagCentre_rank κ nk
  have read : L u=v := diagLift_read κ v
  have withSet (E : Finset (Vec k 6)) (card : E.card≤3) (values : ∀ y∈E,L y=L u)
      (cover : ∀ (b r : k) (x : Vec k 3), let z := -(b • sixTernarySquare x+r • sixTernarySquare (x+p))
        L z=L u → z∈E) :
      ‖ternaryScalarFibreSum ψ (ternaryRankTwoValue κ) G c p v w‖≤3*A*residueSize k := by
    have h := transfer k H L (fun x ↦ (diagProjection_values κ x).trans (model x).symm) ψ nt c p (L u) w E values cover
      (by simpa only [model,read,residual] using off)
    have bound : (E.card:ℝ)*(A*residueSize k)≤3*A*residueSize k :=
      (mul_le_mul_of_nonneg_right (show (E.card:ℝ)≤3 by exact_mod_cast card) (mul_nonneg a.le (Nat.cast_nonneg _))).trans_eq
        (by change (3:ℝ)*(A*residueSize k)=3*A*residueSize k; ring)
    simpa only [modelMap,read,residual] using h.trans bound
  by_cases np : p 2≠0
  · have transverse : p∉(sixTernarySymmetric c₀).mulVecLin.range := by
      rintro ⟨x,eq⟩
      have h := congrFun eq 2
      change ((sixTernarySymmetric (diagCentre κ)) *ᵥ x) 2=p 2 at h
      rw [diagCentre_matrix,Matrix.mulVec_diagonal] at h
      exact np (by simpa using h.symm)
    obtain ⟨E,card,values,cover⟩ := fiveTernary_rankTwo_transverseLifts L c₀ u ker rank p transverse
    exact withSet E (by omega) values cover
  by_cases nv : v 4≠0
  · obtain ⟨E,card,values,cover⟩ := fiveTernary_regularPencil_lifts L c₀ u ker p (diagPencil_regular κ nk v nv)
    exact withSet E card values cover
  have hp := not_not.mp np
  have hv := not_not.mp nv
  have empty (b r : k) (x : Vec k 3) : ¬(b*r*(b+r)≠0 ∧ b • ternaryRankTwoValue κ x+r • ternaryRankTwoValue κ (x+p)= -v) := by
    rintro ⟨active,eq⟩
    have last : b*x 2^2+r*(x 2+p 2)^2= -(v 4) := congrFun eq 4
    rw [hp,hv,neg_zero,add_zero] at last
    have z : x 2=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp ((mul_eq_zero.mp
      (by linear_combination last : (b+r)*x 2^2=0)).resolve_left (right_ne_zero_of_mul active))
    have left := congrFun eq 2
    have right := congrFun eq 3
    simp [ternaryRankTwoValue,z,hp] at left right
    exact outside.elim (· hp) (Or.elim · (· left) (Or.elim · (· right) (· hv)))
  simp only [ternaryScalarFibreSum,empty,ite_false,Finset.sum_const_zero,norm_zero]
  exact mul_nonneg (by positivity) (Nat.cast_nonneg _)

end DimensionGrowth
