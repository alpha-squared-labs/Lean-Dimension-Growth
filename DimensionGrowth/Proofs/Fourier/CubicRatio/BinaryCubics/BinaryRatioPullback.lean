/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.BinaryRatioPolynomialCoordinates
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioRankGraph
public import DimensionGrowth.Statements.Polars
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! A fixed graph presentation of the binary family vC(Z)+l(Z) for
the unramified-chart input of `Claim.ratioDescent`. Its pullback on the original ratio
curve has a polynomial representative and the actual frequency kappa. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.CubicRatio
open BettiPhaseGraph
variable {k : Type} [Field k]
local notation "K" => Alg k

def binaryFamily (P : Poly k 2) (l : Vec K 2) : Phase k 1 3 where
  domain v := {x | x 2 = v 0 * eval ![x 0,x 1] (geometric P) + (l 0*x 0+l 1*x 1)}
  value _ x := x 2

def jointCubic {n : ℕ} (a b : Fin n) (P : Poly k 2) : Poly K n := aeval ![X a,X b] (geometric P)

theorem eval_jointCubic {n : ℕ} (a b : Fin n) (P : Poly k 2) (x : Vec K n) :
    eval x (jointCubic a b P)=eval ![x a,x b] (geometric P) := by
  rw [jointCubic,eval_coordinate_substitution]
  apply congrArg (fun z ↦ eval z (geometric P))
  funext j;fin_cases j <;> simp [topTwistChartMap]

theorem binaryFamily_bounded (P : Poly k 2) (l : Vec K 2) : ∃ b,(binaryFamily P l).bounded b := by
  let F : Poly K 4 := X 3-(X 0*jointCubic 1 2 P + (C (l 0)*X 1+C (l 1)*X 2))
  let A := binaryFamily P l
  let S := joint A.domain
  have eq : ∀ x : Vec K 4, x∈S ↔ eval x (1:Poly K 4)≠0 ∧ ∀ p∈[F],eval x p=0 := by
    intro x
    change (x 3=x 0*eval ![x 1,x 2] (geometric P)+(l 0*x 1+l 1*x 2)) ↔ _
    simp [F,sub_eq_zero,eval_jointCubic]
  obtain ⟨b,cx⟩ := chartConstructible 1 [F] eq
  obtain ⟨B,hB⟩ := polynomialGraph_complexity 4 b 1
  have val : (fun y : Vec K (1+3) ↦ A.value (front (m:=1) (n:=3) y) (back (m:=1) (n:=3) y))=fun y ↦ eval y (X (3:Fin 4)) := by funext y; simp [A,binaryFamily,back]
  have unit : (fun y : Vec K (1+3) ↦ A.unit (front (m:=1) (n:=3) y) (back (m:=1) (n:=3) y))=fun y ↦ eval y (1:Poly K 4) := by funext y;simp [A,binaryFamily]
  refine ⟨max b B,?_⟩
  unfold Phase.bounded
  let V := fun y : Vec K 4 ↦ A.value (front (m:=1) (n:=3) y) (back (m:=1) (n:=3) y)
  let N := fun y : Vec K 4 ↦ A.unit (front (m:=1) (n:=3) y) (back (m:=1) (n:=3) y)
  change complexity S _ ∧ complexity (functionGraph S V) _ ∧ complexity (functionGraph S N) _ ∧ regOn S V ∧ regOn S N ∧ ∀ x ∈ S,N x≠0
  change V=_ at val
  change N=_ at unit
  rw [val,unit]
  exact ⟨cx.enlarge (le_max_left ..),(hB _ _ _ cx (by simp)).enlarge (le_max_right ..),
    (hB _ _ _ cx (by simp)).enlarge (le_max_right ..),polynomialRegOn _ _,polynomialRegOn _ _,by simp⟩

def graphSource (P : Poly k 2) (U : k) (w : Vec K 3) : Set (Vec K 5) :=
  (Deligne.phaseCoordinateGraph (ratioPhase P U)).domain w

def pullSource (P : Poly k 2) (U : k) (w : Vec K 3) : Set (Vec K 5) :=
  (ratioPullback (binaryFamily P ![w 0,w 1]) (algebraMap k K U) (w 2) false).domain 0

def binaryDen {F : Type} [Field F] (r : Fin 5) : Poly F 5 := X r*(1-X r)

def originalEquations (P : Poly k 2) (U : k) (w : Vec K 3) : List (Poly K 5) :=
  [((X 3-(C (w 0)*X 0+C (w 1)*X 1))+C (w 2)*X 2)*binaryDen 2-
    C (algebraMap k K U)*jointCubic 0 1 P,X 4-1]

def pullEquations (P : Poly k 2) (U : k) (w : Vec K 3) : List (Poly K 5) :=
  [(X 2-(C (w 0)*X 0+C (w 1)*X 1))*binaryDen 3-C (algebraMap k K U)*jointCubic 0 1 P,X 4]

theorem originalMask (P : Poly k 2) (U : k) (w : Vec K 3) (x : Vec K 5) :
    x∈graphSource P U w ↔ eval x (binaryDen 2)≠0 ∧ ∀ p∈originalEquations P U w,eval x p=0 := by
  let r := x 2
  let d := r*(1-r)
  let L := w 0*x 0+w 1*x 1
  let u := algebraMap k K U*eval ![x 0,x 1] (geometric P)
  let t := w 2*r
  have v : (ratioPhase P U).value w (front (n:=2) x)=u/d+L-t := by
    change _ * eval _ _ / _ + dot _ _ - _=_
    have fr : front (n:=1) (front (m:=3) (n:=2) x) = ![x 0,x 1] := by funext j;fin_cases j <;> rfl
    rw [fr]
    simp [u,d,L,t,r,dot,Fin.sum_univ_two,front]
  have den : (r≠0 ∧ r≠1) ↔ d≠0 := by change _ ↔ r*(1-r)≠0; rw [mul_ne_zero_iff,sub_ne_zero];tauto
  change ((r≠0 ∧ r≠1) ∧ back (m:=3) x= ![_,1]) ↔ _
  rw [den,v]
  simp only [originalEquations,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    map_sub,map_one,map_mul,map_add,eval_X,eval_C,eval_jointCubic,binaryDen,sub_eq_zero]
  change (d≠0 ∧ back (m:=3) x= ![u/d+L-t,1]) ↔ d≠0 ∧ (x 3-L+t)*d=u ∧ x 4=1
  constructor
  · rintro ⟨hd,coords⟩
    have phase : x 3=u/d+L-t := congrFun coords 0
    exact ⟨hd,by rw [phase,show (u/d+L-t-L+t)=u/d by ring,div_mul_cancel₀ _ hd],congrFun coords 1⟩
  · rintro ⟨hd,e,u1⟩
    refine ⟨hd,funext fun j ↦ ?_⟩
    fin_cases j
    · change x 3=u/d+L-t
      rw [←e,mul_div_cancel_right₀ _ hd]
      ring
    · exact u1

theorem pullMask (P : Poly k 2) (U : k) (w : Vec K 3) (x : Vec K 5) :
    x∈pullSource P U w ↔ eval x (binaryDen 3)≠0 ∧ ∀ p∈pullEquations P U w,eval x p=0 := by
  let d := x 3*(1-x 3)
  let u := algebraMap k K U
  let p := eval ![x 0,x 1] (geometric P)
  let l := w 0*x 0+w 1*x 1
  change (d≠0 ∧ x 4=0 ∧ x 2=u/d*p+l) ↔ _
  simp only [pullEquations,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    map_sub,map_one,map_mul,map_add,eval_X,eval_C,eval_jointCubic,binaryDen,sub_eq_zero]
  change (d≠0 ∧ x 4=0 ∧ x 2=u/d*p+l) ↔ d≠0 ∧ (x 2-l)*d=u*p ∧ x 4=0
  constructor
  · rintro ⟨nd,e,v⟩
    refine ⟨nd,?_,e⟩
    rw [v,add_sub_cancel_right]
    field_simp
  · rintro ⟨nd,v,e⟩
    refine ⟨nd,e,?_⟩
    have h := (eq_div_iff nd).mpr v
    rw [div_mul_eq_mul_div]
    exact (sub_eq_iff_eq_add.mp h)

end DimensionGrowth.CubicRatio
