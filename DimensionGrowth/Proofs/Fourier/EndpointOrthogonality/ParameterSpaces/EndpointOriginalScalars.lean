/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointOriginalPhase
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters

/-! The phase of `Claim.nonsplitOrthogonality` before passing to geometric free coordinates.
Both scalars remain in the ground field. In the single-endpoint sum
the second scalar is the closed coordinate r=0. -/

@[expose] public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
/-- Over the ground field the trace of a polynomial phase with constant
unit is its masked character sum in the original coordinates. -/
theorem polynomialPhase_ground_sum {k : Type} [Field k] [Fintype k] {n : ℕ}
    (D : Set (Vec (Alg k) n)) (P : Poly k n) (ψ : AddChar k ℂ) :
    extensionSum (polynomialPhase D P) (Algebra.ofId k (Alg k)) ψ 0 =
      ∑ y : Vec k n, if geomGrid D y then ψ (eval y P) else 0 := by
  let ι := Algebra.ofId k (Alg k)
  have inv (a : k) : geometricValue ι (ι a)=a := Function.leftInverse_invFun ι.injective a
  have one : geometricValue ι 1=1 := by simpa only [map_one] using inv 1
  have val (y : Vec k n) : geometricValue ι (eval (extendVec ι.toRingHom y) (geometric P))=eval y P :=
    (congrArg (geometricValue ι) (MvPolynomial.map_eval ι.toRingHom y P).symm).trans (inv _)
  unfold extensionSum
  apply Finset.sum_congr rfl
  intro y _
  change (if _∈D then (quadraticChar k (geometricValue ι 1) : ℂ) *
    extendChar ψ (geometricValue ι (eval (extendVec ι.toRingHom y) (geometric P))) else 0)=_
  simp only [one,map_one,Int.cast_one,one_mul,val,extendChar,AddChar.coe_mk,Algebra.trace_self_apply]
  rfl

namespace Endpoint

variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

def originalScalarDomain (h : Vec k n) (pair : Bool) : Set (Vec (Alg k) (2+n)) :=
  {u | scalars pair (front u 0) (front u 1) ∧ back u∈E.openSet ∧
    (pair=true → back u+extendVec (algebraMap k (Alg k)) h∈E.openSet)}

def originalScalarPolynomial (h l : Vec k n) : Poly k (2+n) :=
  X ((0 : Fin 2).castAdd n)*rename (Fin.natAdd 2) E.F +
  X ((1 : Fin 2).castAdd n)*rename (Fin.natAdd 2) (affineTranslate h E.F) +
  rename (Fin.natAdd 2) (linForm l)

def originalScalarPhase (h l : Vec k n) (pair : Bool) : Phase k 0 (2+n) :=
  polynomialPhase (E.originalScalarDomain h pair) (E.originalScalarPolynomial h l)

theorem originalScalarPhase_definedOver (h l : Vec k n) (pair : Bool) :
    (E.originalScalarPhase h l pair).definedOver := by
  apply polynomialPhase_definedOver
  intro σ u
  let x := back (m:=2) u
  let h' := extendVec (algebraMap k (Alg k)) h
  have shifted : extendVec σ.toRingHom x+h'=extendVec σ.toRingHom (x+h') := by
    funext i
    change σ (x i) + algebraMap k (Alg k) (h i) = σ (x i + algebraMap k (Alg k) (h i))
    rw [map_add,σ.commutes]
  change (scalars pair (σ (front u 0)) (σ (front u 1)) ∧ extendVec σ.toRingHom x∈E.openSet ∧
    (pair=true → extendVec σ.toRingHom x+h'∈E.openSet)) ↔ _
  rw [shifted,E.descent,E.descent]
  cases pair <;> simp [originalScalarDomain,scalars,←map_add,x,h']

private theorem translatedOpen_complexity {b : ℕ} (mask : complexity E.openSet b) (h : Vec k n) :
    complexity {x | x+extendVec (algebraMap k (Alg k)) h∈E.openSet} ((n+n)+b) := by
  let K := Alg k
  let L : Vec K (n+n) →ₗ[K] Vec K n := LinearMap.pi fun i ↦
    (LinearMap.proj (i.natAdd n) : Vec K (n+n) →ₗ[K] K) + LinearMap.proj (i.castAdd n)
  have cx := (complexity_linearPullback L mask).fibre (extendVec (algebraMap k K) h)
  have read (y x : Vec K n) : L (Fin.append y x)=x+y := by
    funext i
    exact congrArg₂ (·+·) (Fin.append_right y x i) (Fin.append_left y x i)
  convert cx using 1
  ext x
  change _ ↔ L (Fin.append _ x)∈E.openSet
  rw [read]
  rfl

theorem originalScalarPolynomial_degree (h l : Vec k n) :
    (geometric (E.originalScalarPolynomial h l)).totalDegree ≤ 4 := by
  have degree (P : Poly k n) : (geometric P).totalDegree = P.totalDegree :=
    congrArg (fun s : Finset (Fin n →₀ ℕ) ↦ s.sup fun a ↦ a.sum fun _ e ↦ e)
      (support_map_of_injective P (algebraMap k (Alg k)).injective)
  have deg : E.F.totalDegree≤3 := (degree E.F).ge.trans (endpoint_geometricCubicDegree E)
  have linear : (linForm l).totalDegree≤1 :=
    (IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X (l i) i).totalDegree_le
  have term (i : Fin 2) (P : Poly k n) (bound : P.totalDegree≤3) :
      (X (i.castAdd n)*rename (Fin.natAdd 2) P).totalDegree≤4 :=
    (totalDegree_mul ..).trans (Nat.add_le_add (by simp) ((totalDegree_rename_le ..).trans bound))
  have total : (E.originalScalarPolynomial h l).totalDegree≤4 :=
    (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans
      (max_le (term 0 _ deg) (term 1 _ ((affineTranslate_degree ..).le.trans deg))))
      ((totalDegree_rename_le ..).trans (linear.trans (by decide))))
  exact (Finset.sup_mono (support_map_subset _ _)).trans total

theorem originalScalarPhase_bounded (n b : ℕ) : ∃ B, ∀ (k : Type) [Field k] (f t : ℕ)
    (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool), complexity E.openSet b →
      (E.originalScalarPhase h l pair).bounded B := by
  let c := n+n+b
  let d := b+c+b*c
  let a := (2+n)+d
  let s := (2+n)+3+1
  obtain ⟨B,size⟩ := geometricPolynomialPhase_bounded (2+n) (a+s+a*s) 4
  refine ⟨B,?_⟩
  intro k _ f t E h l pair mask
  let K := Alg k
  let h' := extendVec (algebraMap k K) h
  let O := {x | x∈E.openSet ∧ (pair=true → x+h'∈E.openSet)}
  have op : complexity O d := by
    cases pair
    · simpa [O] using mask.enlarge (show b≤d by dsimp only [d]; omega)
    · simpa [O,Set.inter_def,d,c,h'] using mask.inter (E.translatedOpen_complexity mask h)
  let x : Poly K (2+n) := X ((0 : Fin 2).castAdd n)
  let y : Poly K (2+n) := X ((1 : Fin 2).castAdd n)
  let Z : Chart K (2+n) := if pair then ⟨[],[x,y,x+y]⟩ else ⟨[y],[x]⟩
  have chart : Z.bounded 3 := by
    have deg := totalDegree_add x y
    have both : (x+y).totalDegree≤3 := deg.trans (by simp [x,y])
    cases pair <;> simp [Z,Chart.bounded,x,y] at both ⊢; exact both
  have chars (u : Vec K (2+n)) : u∈Z.carrier ↔ scalars pair (front u 0) (front u 1) := by
    cases pair <;> simp [Z,Chart.carrier,scalars,x,y,front,and_comm]
  apply size
  · have eq : E.originalScalarDomain h pair = {u | back u∈O} ∩ Z.carrier := by
      ext u
      change (_ ∧ _ ∧ _) ↔ (_ ∧ u∈Z.carrier)
      rw [chars,and_comm]
      rfl
    rw [eq]
    exact (op.pullCoordinates (Fin.natAdd 2)).inter (Chart.complexity_carrier chart)
  · exact E.originalScalarPolynomial_degree h l

theorem originalScalarPolynomial_eval (h l : Vec k n) (x : Vec k n) (s : Vec k 2) :
    eval (Fin.append s x) (E.originalScalarPolynomial h l)=
      s 0*eval x E.F+s 1*eval (x+h) E.F+dot l x := by
  have coords : Fin.append s x ∘ Fin.natAdd 2=x := funext (Fin.append_right s x)
  simp only [originalScalarPolynomial,map_add,map_mul,eval_X,Fin.append_left,eval_rename,coords,affineTranslate_eval]
  simp [linForm,dot]

/-- The original one- and two-scalar normalizations multiply the
unmodified residue-field trace. The geometric frame need not descend. -/
theorem originalScalarPhase_trace [Fintype k] (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) :
    E.original ψ h l pair = (Fintype.card k : ℂ) ^ (if pair then (-2 : ℤ) else -1) *
      extensionSum (E.originalScalarPhase h l pair) (Algebra.ofId k (Alg k)) ψ 0 := by
  let ι := Algebra.ofId k (Alg k)
  let P := E.originalScalarPolynomial h l
  let D := E.originalScalarDomain h pair
  have trace : extensionSum (E.originalScalarPhase h l pair) ι ψ 0 =
      ∑ y : Vec k (2+n), if geomGrid D y then ψ (eval y P) else 0 :=
    polynomialPhase_ground_sum D P ψ
  have read (b r : k) (x : Vec k n) : geomGrid D (Fin.append ![b,r] x) ↔
      scalars pair b r ∧ geomGrid E.openSet x ∧ (pair=true → geomGrid E.openSet (x+h)) := by
    let y := extendVec ι.toRingHom (Fin.append ![b,r] x)
    have head (i : Fin 2) : front (n:=n) y i=ι (![b,r] i) := congrArg ι (Fin.append_left ..)
    have tail : back (m:=2) y=extendVec ι.toRingHom x := funext fun i ↦ congrArg ι (Fin.append_right ..)
    have shift : extendVec ι.toRingHom x+extendVec ι.toRingHom h=extendVec ι.toRingHom (x+h) := by
      ext i; simp [extendVec]
    change (scalars pair (front y 0) (front y 1) ∧ back y∈E.openSet ∧
      (pair=true → back y+extendVec ι.toRingHom h∈E.openSet)) ↔ _
    rw [head,head,tail,shift]
    cases pair <;> simp [scalars,geomGrid,←map_add,ι,Algebra.ofId]
  rw [Endpoint.original,trace]
  dsimp only
  apply congrArg (_ * ·)
  rw [←(Fin.appendEquiv (α:=k) 2 n).sum_comp,Fintype.sum_prod_type,
    ←(finTwoArrowEquiv k).symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro r _
  change (if scalars pair b r then phaseSum ψ _ _ else 0)=
    ∑ x : Vec k n, if geomGrid D (Fin.append ![b,r] x) then ψ (eval (Fin.append ![b,r] x) P) else 0
  dsimp only [P]
  simp_rw [read,E.originalScalarPolynomial_eval]
  by_cases sc : scalars pair b r
  · simp [sc,phaseSum,geomGrid]
  · simp [sc]

end Endpoint
end DimensionGrowth
