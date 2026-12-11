/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentreTrace
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentreKloosterman
import Mathlib.Tactic.ComputeDegree

/-! On the nonproportional square-centre chart with nonzero residual cube,
the complete two-variable trace reduces, up to an O(q) mask error, to
one polynomial pullback of the rank-two Kloosterman sum. The pullback is
nonconstant for every twisting frequency. -/

@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def squareCentreKlParameterValue {R : Type} [CommRing R] (a μ δ κ m d e x : R) : R :=
  κ*x*(μ*x-δ)*(δ*m+d*x+e*x^2+κ*(x+a)^2*(μ*x^2-2*(δ+μ*a)*x+δ*a))

def squareCentreKlTwistValue {R : Type} [CommRing R] (a μ δ κ m d e x : R) : R :=
  -d-e*x-μ*m+κ*(μ*(x+a)^3-3*x*(μ*x-δ)*(x+a))

def squareCentreKloostermanParameter (a μ δ κ m d e : k) : Polynomial k :=
  squareCentreKlParameterValue (C a) (C μ) (C δ) (C κ) (C m) (C d) (C e) X

def squareCentreKloostermanTwist (a μ δ κ m d e : k) : Polynomial k :=
  squareCentreKlTwistValue (C a) (C μ) (C δ) (C κ) (C m) (C d) (C e) X

private theorem kl_parameter_eval (a μ δ κ m d e x : k) :
    (squareCentreKloostermanParameter a μ δ κ m d e).eval x=squareCentreKlParameterValue a μ
      δ κ m d e x := by
  simp [squareCentreKloostermanParameter,squareCentreKlParameterValue]

private theorem kl_twist_eval (a μ δ κ m d e x : k) :
    (squareCentreKloostermanTwist a μ δ κ m d e).eval x=squareCentreKlTwistValue a μ δ κ m
      d e x := by
  simp [squareCentreKloostermanTwist,squareCentreKlTwistValue]

/-- The degree cannot fall at a special original frequency. In the branch
μ=0 its leading coefficient is 2κ²δ². Otherwise it is κ²μ². -/
theorem fiveTernary_klPullback_degrees [NeZero (2:k)] (a μ δ κ m d e : k) (nd : δ≠0) (nk : κ≠0) :
    let P := squareCentreKloostermanParameter a μ δ κ m d e
    (P.natDegree=if μ=0 then 4 else 6) ∧
      (P.leadingCoeff=if μ=0 then 2*κ^2*δ^2 else κ^2*μ^2) ∧
      (squareCentreKloostermanTwist a μ δ κ m d e).natDegree≤3 := by
  intro P
  have tw : (squareCentreKloostermanTwist a μ δ κ m d e).natDegree≤3 := by
    unfold squareCentreKloostermanTwist squareCentreKlTwistValue;compute_degree
  by_cases zero : μ=0
  · subst μ
    simp only [ite_true]
    have deg : P.natDegree≤4 := by
      simp only [P, squareCentreKloostermanParameter, squareCentreKlParameterValue, map_zero,
        zero_mul, add_zero, zero_sub];compute_degree!
    have lead : P.coeff 4=2*κ^2*δ^2 := by
      simp only [P, squareCentreKloostermanParameter, squareCentreKlParameterValue, map_zero,
        zero_mul, add_zero, zero_sub];compute_degree!;ring
    have exactDegree := natDegree_eq_of_le_of_coeff_ne_zero deg (lead ▸ mul_ne_zero
      (mul_ne_zero (NeZero.ne _) (pow_ne_zero 2 nk)) (pow_ne_zero 2 nd))
    exact ⟨exactDegree,by rwa [leadingCoeff,exactDegree],tw⟩
  · simp only [ite_eq_right zero]
    have deg : P.natDegree≤6 := by
      dsimp [P,squareCentreKloostermanParameter,squareCentreKlParameterValue];compute_degree
    have lead : P.coeff 6=κ^2*μ^2 := by
      dsimp [P,squareCentreKloostermanParameter,squareCentreKlParameterValue];compute_degree!;ring
    have exactDegree := natDegree_eq_of_le_of_coeff_ne_zero deg (lead ▸ mul_ne_zero
      (pow_ne_zero 2 nk) (pow_ne_zero 2 zero))
    exact ⟨exactDegree,by rwa [leadingCoeff,exactDegree],tw⟩

private theorem kl_parameters (a μ δ κ m d e x : k) (nx : x≠0) :
    let A := squareCentreRayLinear a μ δ κ m d e x⁻¹
    let G := κ*(μ-x⁻¹*δ)/(x⁻¹)^3
    A*G=squareCentreKlParameterValue a μ δ κ m d e x ∧ squareCentreRayConstant a μ δ κ m
      d e x⁻¹=squareCentreKlTwistValue a μ δ κ m d e x := by
  simp only [squareCentreKlParameterValue, squareCentreKlTwistValue, squareCentreRayLinear,
    squareCentreRayConstant]
  constructor <;> field_simp <;> ring

private theorem squareRay_kl_error [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1) (a μ δ κ m d e : k)
    (nd : δ≠0) (nk : κ≠0) (x : k) :
    let f (s : k) := squareCentrePhase a μ δ κ m d e s (s*x)
    let P := squareCentreKlParameterValue a μ δ κ m d e x
    let R := squareCentreKlTwistValue a μ δ κ m d e x
    ‖(∑ s : k,if squareCentreChartOpen μ δ s (s*x) then ψ (f s) else 0)-ψ R*kloostermanSum
      ψ 1 P‖≤3 := by
  intro f P R
  by_cases invalid : x=0 ∨ μ*x-δ=0
  · have empty (s : k) : ¬squareCentreChartOpen μ δ s (s*x) := by
      rintro ⟨_,_,hy,_,hr,_⟩
      rcases invalid with h|h
      · exact hy (by simp [h])
      · exact hr (by linear_combination -s*h)
    have zero : P=0 := by rcases invalid with h|h <;> simp [P,squareCentreKlParameterValue,h]
    simp only [empty,ite_false,Finset.sum_const_zero,zero,kloosterman_zero
      ψ nt,one_ne_zero,ite_false,
      zero_sub,norm_neg,norm_mul,AddChar.norm_apply,one_mul,norm_one]
    norm_num
  push Not at invalid
  obtain ⟨nx,live⟩ := invalid
  let u := x⁻¹
  let A := squareCentreRayLinear a μ δ κ m d e u
  let G := κ*(μ-u*δ)/u^3
  have un : u≠0 := inv_ne_zero nx
  have gn : G≠0 := div_ne_zero (mul_ne_zero nk
    (fun h ↦ live (by dsimp [u] at h;field_simp at h;linear_combination h))) (pow_ne_zero 3 un)
  obtain ⟨param,twist⟩ := kl_parameters a μ δ κ m d e x nx
  have on (s : k) (hs : s≠0) (ht : s+1≠0) : f s=A*(s+1)+G/(s+1)+R := by
    have eq := fiveTernary_squareCentre_reciprocal a μ δ κ m d e u
      (s*x) un (mul_ne_zero hs nx) (by simpa [u,nx] using ht)
    simpa [u,nx,f,A,G,twist,R,mul_assoc] using eq
  let S (s : k) := if squareCentreChartOpen μ δ s (s*x) then ψ (f s) else 0
  let T (s : k) := if s+1=0 then 0 else ψ (A*(s+1)+G/(s+1)+R)
  have complete : (∑ s : k,T s)=ψ R*kloostermanSum ψ 1 P := by
    rw [show kloostermanSum ψ 1 P=kloostermanSum ψ A G from by
      rw [kloosterman_swap ψ A G,kloosterman_scale ψ G A gn,mul_comm G
        A];exact congrArg (kloostermanSum ψ 1) param.symm]
    rw [kloostermanSum,Finset.mul_sum,←Equiv.sum_comp
      (Equiv.addRight (1:k)) (fun z : k ↦ ψ R*(if z=0 then 0 else ψ (A*z+G/z)))]
    apply Finset.sum_congr rfl
    intro s _
    change T s=ψ R*(if s+1=0 then 0 else ψ (A*(s+1)+G/(s+1)))
    by_cases h : s+1=0 <;> simp [T,h,AddChar.map_add_eq_mul,mul_comm]
  let bad : Finset k := {0,δ/(μ*x-δ),δ/(μ*x-2*δ)}
  have covered (s : k) (outside : s∉bad) (ht : s+1≠0) : squareCentreChartOpen μ δ s (s*x) := by
    have ne : s≠0 ∧ s≠δ/(μ*x-δ) ∧ s≠δ/(μ*x-2*δ) := by simpa [bad] using outside
    refine ⟨ne.1,ht,mul_ne_zero ne.1 nx,?_,?_,?_⟩
    · exact fun h ↦ ne.2.1 ((eq_div_iff live).mpr (by linear_combination h))
    · intro h
      exact (mul_ne_zero ne.1 live) (by linear_combination -h)
    · intro h
      have rel : s*(μ*x-2*δ)=δ := by linear_combination h
      have nz : μ*x-2*δ≠0 := fun z ↦ nd (by simpa [z] using rel.symm)
      exact ne.2.2 ((eq_div_iff nz).mpr rel)
  change ‖(∑ s,S s)-ψ R*kloostermanSum ψ 1 P‖≤3
  rw [←complete,←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ s : k, if s∈bad then (1:ℝ) else 0 := Finset.sum_le_sum fun s _ ↦ by
      by_cases keep : squareCentreChartOpen μ δ s (s*x)
      · simp only [S,T,keep,ite_true,ite_eq_right keep.2.1,on s keep.1 keep.2.1,sub_self,norm_zero]
        split_ifs <;> norm_num
      · by_cases ht : s+1=0
        · simp only [S,T,keep,ht,ite_false,ite_true,sub_self,norm_zero];split_ifs <;> norm_num
        have hit : s∈bad := by by_contra out;exact keep (covered s out ht)
        simp only [S,T,keep,ht,hit,ite_false,ite_true,zero_sub,norm_neg,AddChar.norm_apply,le_refl]
    _ = (bad.card:ℝ) := by simp
    _ ≤ 3 := by exact_mod_cast (Finset.card_le_three : bad.card≤3)

/-- The bare ruled-chart sum differs from the complete mixed Kloosterman
sum by at most three missing terms for each value of x. -/
theorem fiveTernary_squareChart_klPullback [Fintype k] (a μ δ κ m d e : k) (nd : δ≠0) (nk : κ≠0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) :
    let F := squareCentreKloostermanParameter a μ δ κ m d e
    let R := squareCentreKloostermanTwist a μ δ κ m d e
    ‖(∑ y : k,∑ s : k,if squareCentreChartOpen μ δ s y then ψ (squareCentrePhase a μ δ κ m d e
      s y) else 0) -
      ∑ x : k,ψ (R.eval x)*kloostermanSum ψ 1 (F.eval x)‖≤3*residueSize k := by
  intro F R
  let f (s y : k) := squareCentrePhase a μ δ κ m d e s y
  let S (s y : k) := if squareCentreChartOpen μ δ s y then ψ (f s y) else 0
  change ‖(∑ y : k,∑ s : k,S s y)-_‖≤_
  have scale (s : k) : (∑ y : k,S s y)=∑ x : k,S s (s*x) := by
    by_cases zero : s=0
    · simp [zero,S,squareCentreChartOpen]
    exact (Equiv.sum_comp (Equiv.mulLeft₀ s zero) (S s)).symm
  rw [Finset.sum_comm]
  simp_rw [scale]
  rw [Finset.sum_comm,←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _x : k,(3:ℝ) := Finset.sum_le_sum fun x _ ↦ by
      simpa only [S,f,F,R,kl_parameter_eval,kl_twist_eval] using squareRay_kl_error ψ nt a μ
        δ κ m d e nd nk x
    _ = _ := by simp [residueSize,mul_comm]

/-- A single complete one-dimensional sum approximates the original
masked double-endpoint trace with error at most 3q. At roots of the
pullback parameter the completed Kloosterman trace is −1. -/
theorem fiveTernary_nonproportional_klPullback [Fintype k]
    (H : NormalForms k 3 5)
      (M : NormalForms (Alg k) 3 5) (defined : ∀ i,M.outputs i=geometric (H.outputs i))
    (model : ∀ x,H.mapValue x=ternarySquareCentreMap x) (κ : k) (res : ∀ x,MvPolynomial.eval x
      H.residual=κ*(x 2)^3)
    (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0) (μ δ : k) (nd : δ≠0) (nk : κ≠0)
    (c : Vec k 5) (l : Vec k 3) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    let V := twoEndpointTrace H M ψ (Fin.append p (squareCentreFrequency p μ δ)) (Fin.append c l)
    let A := squareCentrePhaseCoefficientMap p μ δ (Fin.append c l)
    let F := squareCentreKloostermanParameter (p 2) μ δ κ (A 0) (A 1) (A 2)
    let R := squareCentreKloostermanTwist (p 2) μ δ κ (A 0) (A 1) (A 2)
    ‖V-∑ x : k,ψ (R.eval x)*kloostermanSum ψ 1 (F.eval x)‖≤3*residueSize k := by
  intro V A F R
  let f (s y : k) := squareCentrePhase (p 2) μ δ κ (A 0) (A 1) (A 2) s y
  let S (s y : k) := if squareCentreChartOpen μ δ s y then ψ (f s y) else 0
  have tr : V=∑ y : k,∑ s : k,S s y := by
    have eq := fiveTernary_squareCentre_trace H M defined model κ res p P μ δ nd c l ψ
    let m := dot c (ternarySquareCentreMap p)
    let h := squareCentreMixedCoefficient c p
    have coords : A=![m,dot l p-μ*m+δ*h,l 2-μ*h] := by
      change ![_,_,_]=_
      rw [show front (Fin.append c l)=c from funext (Fin.append_left c l),
        show back (Fin.append c l)=l from funext (Fin.append_right c l)]
    have e₀ : A 0=m := coords ▸ rfl
    have e₁ : A 1=dot l p-μ*m+δ*h := coords ▸ rfl
    have e₂ : A 2=l 2-μ*h := coords ▸ rfl
    simpa only [V,S,f,e₀,e₁,e₂,m,h] using eq
  rw [tr]
  exact fiveTernary_squareChart_klPullback (p 2) μ δ κ (A 0) (A 1) (A 2) nd nk ψ nt

/-- The polynomial gives a separable morphism of curves in each
characteristic used in the two-prime argument. -/
theorem fiveTernary_klPullback_derivative [NeZero (2:k)] [NeZero (3:k)]
    (a μ δ κ m d e : k) (nd : δ≠0) (nk : κ≠0) :
    (squareCentreKloostermanParameter a μ δ κ m d e).derivative≠0 := by
  let P := squareCentreKloostermanParameter a μ δ κ m d e
  have deg := (fiveTernary_klPullback_degrees a μ δ κ m d e nd nk).1
  have nz {j : ℕ} (d : P.natDegree=j+1) : P.coeff (j+1)≠0 := by
    rw [←d,←leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (fun h ↦ by simp [h] at d)
  intro zero
  change P.derivative=0 at zero
  have van (j : ℕ) : P.coeff (j+1)*((j:k)+1)=0 := by
    simpa only [coeff_derivative,coeff_zero] using congrArg (fun f : Polynomial k ↦ f.coeff j) zero
  by_cases off : μ=0
  · have h := nz (j:=3) (by simpa [off,P] using deg)
    have four : (3:k)+1≠0 :=
      by rw [show (3:k)+1=2*2 by ring];exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
    exact mul_ne_zero h four (van 3)
  · have h := nz (j:=5) (by simpa [off,P] using deg)
    have six : (5:k)+1≠0 :=
      by rw [show (5:k)+1=2*3 by ring];exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
    exact mul_ne_zero h six (van 5)

/-- The sole numerical hypothesis is a one-dimensional rank-two
Kloosterman pullback estimate, stated with the original unnormalized sums. -/
theorem fiveTernary_squareChart_of_mixedKloosterman [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (a μ δ κ m d e : k) (nd : δ≠0) (nk : κ≠0) (ψ : AddChar k ℂ) (nt : ψ≠1) (A : ℝ)
    (estimate : ∀ F R : Polynomial k, (F.natDegree=4 ∨ F.natDegree=6) →
      F.derivative≠0 → R.natDegree≤3 →
      ‖∑ x : k,ψ (R.eval x)*kloostermanSum ψ 1 (F.eval x)‖≤A*residueSize k) :
    ‖∑ y : k,∑ s : k,if squareCentreChartOpen μ δ s y then ψ (squareCentrePhase a μ δ κ m d e s
      y) else 0‖≤(A+3)*residueSize k := by
  let F := squareCentreKloostermanParameter a μ δ κ m d e
  let R := squareCentreKloostermanTwist a μ δ κ m d e
  let S := ∑ x : k,ψ (R.eval x)*kloostermanSum ψ 1 (F.eval x)
  let V := ∑ y : k,∑ s : k,if squareCentreChartOpen μ δ s y then ψ (squareCentrePhase a μ δ κ
    m d e s y) else 0
  have err : ‖V-S‖≤3*residueSize k := fiveTernary_squareChart_klPullback a μ δ κ m d e nd nk ψ nt
  have deg := fiveTernary_klPullback_degrees a μ δ κ m d e nd nk
  have ds : F.natDegree=4 ∨ F.natDegree=6 := by
    by_cases h : μ=0
    · exact Or.inl (by simpa only [ite_eq_left h] using deg.1)
    · exact Or.inr (by simpa only [ite_eq_right h] using deg.1)
  have bound : ‖S‖≤A*residueSize k := estimate F R ds (fiveTernary_klPullback_derivative _ _ _
    _ _ _ _ nd nk) deg.2.2
  have tri := norm_add_le (V-S) S
  rw [sub_add_cancel] at tri
  change ‖V‖≤_
  linarith

end DimensionGrowth
