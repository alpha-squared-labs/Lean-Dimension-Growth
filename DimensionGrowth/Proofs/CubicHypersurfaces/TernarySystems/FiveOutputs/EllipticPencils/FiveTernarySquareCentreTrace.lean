/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentreSum
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentreKloosterman
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily

/-! Rational reindexing of the actual the eight-variable endpoint estimates trace on the square-centre
chart. The parameter pair, the two scalars and the two endpoint exclusions
are all over the original finite field. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The geometric endpoint mask evaluated at a rational point is the
endpoint mask defined by the five (or more generally `f`) rational forms. -/
private theorem rational_twoEndpointFiber {t f : ℕ} (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (defined : ∀ i,M.outputs i=geometric (H.outputs i)) (p : Vec k t) (v : Vec k f) (z : Vec k (t+2)) :
    let φ := algebraMap k (Alg k)
    geomGrid (twoEndpointFiber M (extendVec φ p) (extendVec φ v)) z ↔ z∈twoEndpointFiber H p v := by
  intro φ
  let x : Vec k t := front z
  let b : k := back z 0
  let r : k := back z 1
  have out (u) : M.mapValue (extendVec φ u)=extendVec φ (H.mapValue u) := by
    funext i
    change eval _ (M.outputs i)=φ (eval u (H.outputs i))
    rw [defined]
    exact (MvPolynomial.map_eval φ u (H.outputs i)).symm
  have add : extendVec φ x+extendVec φ p=extendVec φ (x+p) := by funext i; exact (φ.map_add ..).symm
  have zero (u : Vec k f) : extendVec φ u=0 ↔ u=0 := by
    simp only [funext_iff,extendVec,Pi.zero_apply,map_eq_zero]
  change φ b*φ r*(φ b+φ r)≠0 ∧ M.mapValue (extendVec φ x)≠0 ∧ M.mapValue (extendVec φ x+extendVec φ p)≠0 ∧
    φ b • M.mapValue (extendVec φ x)+φ r • M.mapValue (extendVec φ x+extendVec φ p)= -extendVec φ v ↔ _
  rw [add,out,out]
  simp only [←map_add,←map_mul,map_ne_zero,ne_eq,zero]
  unfold twoEndpointFiber
  simp only [Set.mem_ofPred_eq]
  congr! 3
  simp only [funext_iff,extendVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,←map_mul,←map_add,
    ←map_neg,φ.injective.eq_iff,x,b,r]

private def squareCentreLift (p : Vec k 3) (μ δ : k) (ys : k×k) : Vec k (3+2) :=
  Fin.append (squareCentreEndpointPoint p ys.2 ys.1)
    ![squareCentreLeftScalar μ δ ys.2 ys.1,squareCentreRightScalar μ δ ys.2 ys.1]

private theorem squareCentreLift_injective (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0) (μ δ : k) :
    Function.Injective (squareCentreLift p μ δ) := by
  rintro ⟨y,s⟩ ⟨y',s'⟩ eq
  have centre : squareCentreEndpointPoint p s y=squareCentreEndpointPoint p s' y' := by
    funext i
    simpa only [squareCentreLift,Fin.append_left] using congrFun eq (i.castAdd 2)
  have ss : s=s' := by
    rcases P with h|h
    · exact mul_right_cancel₀ h (congrFun centre 0)
    · exact mul_right_cancel₀ h (congrFun centre 1)
  subst s'
  exact Prod.ext (add_right_cancel (congrFun centre 2) : y=y') rfl

/-- Equality for the rational trace in the original eight frequencies. The
map to the geometric fibre is bijective even at parameters where some
of the boundary factors share a zero. -/
theorem fiveTernary_squareCentre_trace [Fintype k] (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5)
    (defined : ∀ i,M.outputs i=geometric (H.outputs i)) (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (κ : k) (res : ∀ x,eval x H.residual=κ*(x 2)^3) (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0)
    (μ δ : k) (unit : δ≠0) (c : Vec k 5) (l : Vec k 3) (ψ : AddChar k ℂ) :
    let m := dot c (ternarySquareCentreMap p)
    let h := squareCentreMixedCoefficient c p
    twoEndpointTrace H M ψ (Fin.append p (squareCentreFrequency p μ δ)) (Fin.append c l)=
      ∑ y : k,∑ s : k,if squareCentreChartOpen μ δ s y then
        ψ (squareCentrePhase (p 2) μ δ κ m (dot l p-μ*m+δ*h) (l 2-μ*h) s y) else 0 := by
  intro m h
  let v := squareCentreFrequency p μ δ
  let D := Finset.univ.filter (fun ys : k×k ↦ squareCentreChartOpen μ δ ys.2 ys.1)
  let S := Finset.univ.filter (fun z : Vec k (3+2) ↦ z∈twoEndpointFiber H p v)
  let g (ys : k×k) := squareCentrePhase (p 2) μ δ κ m (dot l p-μ*m+δ*h) (l 2-μ*h) ys.2 ys.1
  let f (z : Vec k (3+2)) := let x : Vec k 3 := front z
    back z 0*eval x H.residual+back z 1*eval (x+p) H.residual+
      dot (Fin.append c l) (Fin.append (back z 1 • H.mapValue (x+p)) x)
  have left : twoEndpointTrace H M ψ (Fin.append p v) (Fin.append c l) = ∑ z∈S,ψ (f z) := by
    unfold twoEndpointTrace phaseSum
    rw [show front (Fin.append p v)=p from funext (Fin.append_left p v),
        show back (Fin.append p v)=v from funext (Fin.append_right p v),Finset.sum_filter]
    simp only [Set.mem_ofPred_eq,rational_twoEndpointFiber H M defined]
    rfl
  have right : (∑ ys∈D,ψ (g ys))=∑ y : k,∑ s : k,
      if squareCentreChartOpen μ δ s y then ψ (g (y,s)) else 0 := by
    unfold D
    rw [Finset.sum_filter,Fintype.sum_prod_type]
  change twoEndpointTrace H M ψ (Fin.append p v) (Fin.append c l)=_
  rw [left,←right]
  symm
  apply Finset.sum_bij (fun ys _ ↦ squareCentreLift p μ δ ys)
  · rintro ⟨y,s⟩ hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fiveTernary_exceptionalChart H model p P μ δ unit _ _ _).mpr
      ⟨s,y,rfl,(Finset.mem_filter.mp hs).2,rfl,rfl⟩⟩
  · exact fun _ _ _ _ eq ↦ squareCentreLift_injective p P μ δ eq
  · intro z hz
    let x : Vec k 3 := front z
    let b := back z 0
    let r := back z 1
    have parts : Fin.append x ![b,r]=z := by
      rw [show (![b,r] : Vec k 2)=back z from funext (fun i ↦ by fin_cases i <;> rfl)]
      exact Fin.append_castAdd_natAdd
    obtain ⟨s,y,centre,openSet,first,second⟩ := (fiveTernary_exceptionalChart H model p P μ δ unit x b r).mp
      (parts.symm ▸ (Finset.mem_filter.mp hz).2)
    exact ⟨(y,s),Finset.mem_filter.mpr ⟨Finset.mem_univ _,openSet⟩,by simpa only [squareCentreLift,centre,first,second] using parts⟩
  · rintro ⟨y,s⟩ hs
    obtain ⟨ns,nt,ny,_⟩ := (Finset.mem_filter.mp hs).2
    let x := squareCentreEndpointPoint p s y
    let b := squareCentreLeftScalar μ δ s y
    let r := squareCentreRightScalar μ δ s y
    have pairing (u : Vec k 5) : dot (Fin.append c l) (Fin.append u x)=dot c u+dot l x := by
      rw [dot,Fin.sum_univ_add (a:=5) (b:=3)]
      simp [dot,-Fin.natAdd_eq_addNat]
    apply congrArg ψ
    change g (y,s)=f (Fin.append x ![b,r])
    simp only [f,show front (Fin.append x ![b,r])=x from funext (Fin.append_left x ![b,r]),
      show back (Fin.append x ![b,r])=![b,r] from funext (Fin.append_right x ![b,r]),
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,pairing,res,model]
    calc
      _ = r*dot c (ternarySquareCentreMap (x+p))+dot l x+κ*(b*(x 2)^3+r*((x+p) 2)^3) :=
        (fiveTernary_exceptionalPhase p c l μ δ κ s y ns nt ny).symm
      _ = _ := by
        rw [show dot c (r • ternarySquareCentreMap (x+p))=r*dot c _ from dotProduct_smul ..]
        ring

/-- Bounds on the actual trace, in the original linear frequencies of a
rational square-centre presentation with residual pure cube. The worst row
in the zero-cube case requires three independent frequency equations. -/
theorem fiveTernary_squareCentre_trace_bounds [Fintype k] [NeZero (2:k)]
    (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5)
    (defined : ∀ i,M.outputs i=geometric (H.outputs i)) (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (κ : k) (res : ∀ x,eval x H.residual=κ*(x 2)^3) (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0)
    (μ δ : k) (unit : δ≠0) (c : Vec k 5) (l : Vec k 3) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    let V := twoEndpointTrace H M ψ (Fin.append p (squareCentreFrequency p μ δ)) (Fin.append c l)
    (κ=0 → squareCentrePhaseCoefficientMap p μ δ (Fin.append c l)≠0 → ‖V‖≤8*residueSize k) ∧
    (κ≠0 → ‖V‖≤residueSize k*(3+2*Real.sqrt (residueSize k))) := by
  dsimp only
  rw [fiveTernary_squareCentre_trace H M defined model κ res p P μ δ unit c l ψ]
  let m := dot c (ternarySquareCentreMap p)
  let h := squareCentreMixedCoefficient c p
  let d := dot l p-μ*m+δ*h
  let e := l 2-μ*h
  constructor
  · rintro rfl nonzero
    apply fiveTernary_squareCentre_zeroResidual_sum ψ nt _ μ δ m d e unit
    by_contra! silent
    apply nonzero
    change ![_,_,_]=(0:Vec k 3)
    rw [show front (Fin.append c l)=c from funext (Fin.append_left c l),
      show back (Fin.append c l)=l from funext (Fin.append_right c l)]
    change ![m,d,e]=0
    rw [silent.1,silent.2.1,silent.2.2]
    funext i;fin_cases i <;> rfl
  · have odd : ringChar k≠2 := fun eq ↦ (NeZero.ne (2:k)) (by simpa only [eq,Nat.cast_ofNat] using (ringChar.Nat.cast_ringChar : (ringChar k:k)=0))
    exact fun nonzero ↦ fiveTernary_squareCentre_nonzeroResidual_sum ψ nt odd _ μ δ κ m d e unit nonzero

end DimensionGrowth
