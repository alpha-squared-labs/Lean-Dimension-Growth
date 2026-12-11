/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputMixedNormalForm

/-! Exact reduction of the nonzero exceptional-centre trace in the
six-output split model when the residual cubic is zero. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.SixOutputPureAxis
open SixOutputMixedFrame
variable {k : Type} [Field k]

/-- The barycentre lies over the exceptional direction [1:0] and has nonzero output. -/
def keep (p s : Vec k 4) (b r : k) : Prop :=
  let c := s+(r/(b+r)) • p
  b*r*(b+r)≠0 ∧ values c≠0 ∧ c 1=0

def plane (V U : k) : Vec k 6 := ![V,0,0,U,0,0]

/-- The surviving two endpoint equations retain all exclusions on the two scalars,
both endpoint masks, and the nonzero-centre mask. -/
def allowed (P W V U b r x w : k) : Prop :=
  b*r*(b+r)≠0 ∧ x≠0 ∧ x+P≠0 ∧ b*x+r*(x+P)≠0 ∧
  b*x^2+r*(x+P)^2= -V ∧ b*x*w+r*(x+P)*(w+W)= -U

def phase (P W C D L E r x w : k) : k :=
  r*(x+P)*(C*(x+P)+D*(w+W))+L*x+E*w

private theorem active (s : Vec k 4) : values s ≠ 0 ↔ s 0 ≠ 0 ∨ s 1 ≠ 0 := by
  rw [←not_and_or]
  apply not_congr
  constructor
  · intro eq
    exact ⟨sq_eq_zero_iff.mp (congrFun eq 0),sq_eq_zero_iff.mp (congrFun eq 2)⟩
  · rintro ⟨h₀,h₁⟩
    funext i
    fin_cases i <;> simp [values,h₀,h₁]

private def pack : k × k × k × k ≃ Vec k 4 where
  toFun a := ![a.1,a.2.2.2,a.2.2.1,a.2.1]
  invFun s := (s 0,s 3,s 2,s 1)
  left_inv := by rintro ⟨x,w,z,y⟩;rfl
  right_inv := by intro s;funext i;fin_cases i <;> rfl

private theorem hit (p : Vec k 4) (py : p 1=0) (V U b r x w z y : k) :
    (((values ![x,y,z,w]≠0 ∧ values (![x,y,z,w]+p)≠0) ∧ keep p ![x,y,z,w] b r) ∧
      b • values ![x,y,z,w]+r • values (![x,y,z,w]+p)= -plane V U) ↔
    y=0 ∧ allowed (p 0) (p 3) V U b r x w := by
  let s : Vec k 4 := ![x,y,z,w]
  let c := s+(r/(b+r)) • p
  have cy : c 1=y := by change y+(r/(b+r))*p 1=y; rw [py,mul_zero,add_zero]
  have masks (hy : y=0) :
      (values s≠0 ∧ values (s+p)≠0) ↔ x≠0 ∧ x+p 0≠0 := by
    rw [active,active]
    change ((x≠0 ∨ y≠0) ∧ (x+p 0≠0 ∨ y+p 1≠0)) ↔ _
    simp [hy,py]
  have center (hy : y=0) (ns : b*r*(b+r)≠0) : values c≠0 ↔ b*x+r*(x+p 0)≠0 := by
    have bs := right_ne_zero_of_mul ns
    have eq : (b+r)*c 0=b*x+r*(x+p 0) := by
      change (b+r)*(x+(r/(b+r))*p 0)=_
      field_simp [bs]
      ring
    rw [←eq,mul_ne_zero_iff_left bs,active,cy,hy]
    simp
  have freq (hy : y=0) : b • values s+r • values (s+p)= -plane V U ↔
      b*x^2+r*(x+p 0)^2= -V ∧ b*x*w+r*(x+p 0)*(w+p 3)= -U := by
    constructor
    · intro eq
      exact ⟨congrFun eq 0,by simpa [s,values,plane,mul_assoc] using congrFun eq 3⟩
    · rintro ⟨h₀,h₃⟩
      funext i
      fin_cases i <;> simp [s,values,plane,hy,py] <;> first | exact h₀ | simpa only [mul_assoc] using h₃
  change (((values s≠0 ∧ values (s+p)≠0) ∧ _≠0 ∧ values c≠0 ∧ c 1=0) ∧ _) ↔ _
  rw [cy]
  constructor
  · rintro ⟨⟨hm,ns,hc,hy⟩,eq⟩
    exact ⟨hy,ns,((masks hy).mp hm).1,((masks hy).mp hm).2,(center hy ns).mp hc,(freq hy).mp eq⟩
  · rintro ⟨hy,ns,hx,hx',hc,eq⟩
    exact ⟨⟨(masks hy).mpr ⟨hx,hx'⟩,ns,(center hy ns).mpr hc,hy⟩,(freq hy).mpr eq⟩

private theorem slicePhase (p : Vec k 4) (py : p 1=0) (d : Vec k 6) (l : Vec k 4)
    (r x w z : k) : r*dot d (values (![x,0,z,w]+p))+dot l ![x,0,z,w] =
      phase (p 0) (p 3) (d 0) (d 3) (l 0) (l 3) r x w+l 2*z := by
  simp [dot,values,Fin.sum_univ_succ,py,phase]
  ring

variable [Fintype k]
/-- After the free z-coordinate has been summed, the original paired trace
has only two scalar constraints. Nonzero frequency on z makes the trace vanish. -/
theorem terminal_coordinate_trace {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (R : k → k) (form : ∀ a s,eval (e.symm (a,s)) F=dot a (values s)+R (s 3)) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h l : Vec k n) (V U : k) (py : (e h).2 1=0) (v : normalCovector e l=plane V U) :
    let p := (e h).2
    let d := (e h).1
    let m := tangentCovector e l
    scalarPiece ψ F {y | values (e y).2≠0} (fun _ y b r ↦ keep p (e y).2 b r) h l =
      if m 2=0 then (Fintype.card k:ℂ)^5 *
        ∑ b : k,∑ r : k,∑ x : k,∑ w : k,if allowed (p 0) (p 3) V U b r x w then
          ψ (phase (p 0) (p 3) (d 0) (d 3) (m 0) (m 3) r x w+b*R w+r*R (w+p 3)) else 0
      else 0 := by
  intro p d m
  let q : ℂ := Fintype.card k
  let α (b r x w : k) := phase (p 0) (p 3) (d 0) (d 3) (m 0) (m 3) r x w+b*R w+r*R (w+p 3)
  let I (b r x w : k) := if allowed (p 0) (p 3) V U b r x w then ψ (α b r x w) else 0
  have ortho : (∑ z : k,ψ (m 2*z))=(if m 2=0 then q else 0) := by
    simpa only [q,mul_comm (m 2),Nat.cast_ite,Nat.cast_zero] using
      AddChar.sum_mulShift (m 2) (AddChar.IsPrimitive.of_ne_one nt)
  let H (b r : k) (s : Vec k 4) := if
      (((values s≠0 ∧ values (s+p)≠0) ∧ keep p s b r) ∧ b • values s+r • values (s+p)= -plane V U)
    then ψ (b*R (s 3)+r*(dot d (values (s+p))+R ((s+p) 3))+dot m s) else 0
  have point (b r x w z y : k) : H b r (pack (x,w,z,y)) =
      if y=0 then I b r x w * ψ (m 2*z) else 0 := by
    change (if _ then _ else _) = _
    change (if (((values ![x,y,z,w]≠0 ∧ values (![x,y,z,w]+p)≠0) ∧ keep p ![x,y,z,w] b r) ∧
      b • values ![x,y,z,w]+r • values (![x,y,z,w]+p)= -plane V U)
      then ψ (b*R w+r*(dot d (values (![x,y,z,w]+p))+R (w+p 3))+dot m ![x,y,z,w]) else 0) = _
    rw [if_congr (hit p py V U b r x w z y) rfl rfl]
    by_cases hy : y=0
    · subst y
      have phaseR : b*R w+r*(dot d (values (![x,0,z,w]+p))+R (w+p 3))+dot m ![x,0,z,w] = α b r x w+m 2*z := by
        dsimp [α];linear_combination slicePhase p py d m r x w z
      simp only [true_and,ite_true,phaseR,AddChar.map_add_eq_mul,I]
      split_ifs <;> simp
    · simp [hy]
  have slice (b r : k) : (∑ s : Vec k 4,H b r s)=(if m 2=0 then q else 0)*∑ x : k,∑ w : k,I b r x w := by
    rw [←pack.sum_comp]
    simp only [Fintype.sum_prod_type,point,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      ←Finset.mul_sum,ortho]
    rw [mul_comm,Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul ..).symm
  refine (normalPair_sumCoordinatesOnWhere F e {s | values s≠0} values (fun s ↦ R (s 3)) form ψ nt h l (keep p)).trans ?_
  simp only [Set.mem_ofPred_eq,v]
  change q⁻¹^2*q^6*(∑ b : k,∑ r : k,∑ s : Vec k 4,H b r s) = _
  simp_rw [slice,←Finset.mul_sum]
  by_cases hz : m 2=0
  · have q0 : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [ite_eq_left hz,ite_eq_left hz,←mul_assoc]
    apply congrArg (·*∑ b : k,∑ r : k,∑ x : k,∑ w : k,I b r x w)
    change q⁻¹^2*q^6*q=q^5
    field_simp
  · simp [hz]

/-- After the free z-coordinate has been summed, the original paired trace
has only two scalar constraints. Nonzero frequency on z makes the trace vanish. -/
theorem critical_trace {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (form : ∀ a s,eval (e.symm (a,s)) F=dot a (values s)) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h l : Vec k n) (V U : k) (py : (e h).2 1=0) (v : normalCovector e l=plane V U) :
    let p := (e h).2
    let d := (e h).1
    let m := tangentCovector e l
    scalarPiece ψ F {y | values (e y).2≠0} (fun _ y b r ↦ keep p (e y).2 b r) h l =
      if m 2=0 then (Fintype.card k:ℂ)^5 *
        ∑ b : k,∑ r : k,∑ x : k,∑ w : k,if allowed (p 0) (p 3) V U b r x w then
          ψ (phase (p 0) (p 3) (d 0) (d 3) (m 0) (m 3) r x w) else 0
      else 0 := by
  simpa only [mul_zero,add_zero] using terminal_coordinate_trace F e (fun _ ↦ 0) (by simpa using form) ψ nt h l V U py v

end DimensionGrowth.SixOutputPureAxis
