/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseEvenGauss
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseCentreOutputs
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! Nonzero-centre elimination on the original two endpoint opens. The
regular phase after the u-square has no dependence on the independent
twists in the coefficient displacement and the y,z frequency. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n m d a : ℕ}

def planeBase_nonzeroKeep (p v x : Vec k (m+1)) (b r : k) : Prop :=
  ((x 0≠0 ∧ (x+p) 0≠0) ∧ b*r*(b+r)≠0 ∧ b*x 0+r*(x+p) 0≠0) ∧
    b • (x 0 • x)+r • ((x+p) 0 • (x+p))= -v

def planeBase_nonzeroResidual (G : Mat k d) (C : Poly k (m+1))
    (p : Vec k (m+1)) (h l : Vec k d) (x : Vec k (m+1)) (b r : k) : k :=
  let y := x 0
  let y' := (x+p) 0
  let s := (b*y+r*y')/2
  let v := (2:k)⁻¹ • (l+(r*y') • (G *ᵥ h))
  b*eval x C+r*eval (x+p) C+r*y'/2*quad G h-quad G⁻¹ v/s

theorem planeBase_nonzeroTrace [Fintype k] (F : Poly k n) (G : Mat k d) (C : Poly k (m+1))
    (e : Vec k n ≃ₗ[k] (Vec k (m+1) × Vec k ((m+1)+d)))
    (sym : G.IsSymm) (unit : IsUnit G) (even : d=2*a)
    (block : ∀ c x u,eval (e.symm (c,Fin.append x u)) F=
      dot c (x 0 • x)+x 0/2*quad G u+eval x C)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (h w : Vec k n) :
    let Y := fun z : Vec k n ↦ front (n:=d) (e z).2 0
    let p := front (n:=d) (e h).2
    let du := back (m:=m+1) (e h).2
    let c := (e h).1
    let v := normalCovector e w
    let ell := tangentCovector e w
    scalarPiece ψ F {z | Y z≠0} (fun _ z b r ↦ b*r*(b+r)≠0 ∧ b*Y z+r*Y (z+h)≠0) h w =
      (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^(m+1)*
        ((quadraticChar k ((-1)^a*G.det):ℂ)*(Fintype.card k:ℂ)^a)*
      ∑ b : k,∑ r : k,∑ x : Vec k (m+1),if planeBase_nonzeroKeep p v x b r then
        ψ (planeBase_nonzeroResidual G C p du (back (m:=m+1) ell) x b r+
          dot c (r • ((x+p) 0 • (x+p)))+dot (front (n:=d) ell) x) else 0 := by
  classical
  intro Y p du c v ell
  let t := m+1
  let D (s : Vec k (t+d)) := (front (n:=d) s) 0/2*quad G (back (m:=t) s)+eval (front (n:=d) s) C
  let H (s : Vec k (t+d)) := (front (n:=d) s) 0 • (front (n:=d) s)
  let U := {s : Vec k (t+d) | (front (n:=d) s) 0≠0}
  let keep (s : Vec k (t+d)) (b r : k) := b*r*(b+r)≠0 ∧
    b*(front (n:=d) s) 0+r*(front (n:=d) s+(p:Vec k t)) 0≠0
  have head (x : Vec k t) (u : Vec k d) : front (Fin.append x u)=x := funext (Fin.append_left _ _)
  have tailEq (x : Vec k t) (u : Vec k d) : back (Fin.append x u)=u := funext (Fin.append_right _ _)
  have form (c : Vec k t) (s : Vec k (t+d)) : eval (e.symm (c,s)) F=dot c (H s)+D s := by
    obtain ⟨⟨x,u⟩,rfl⟩ := (splitEndpointCoordinates k t d).symm.surjective s
    change eval (e.symm (c,Fin.append x u)) F=dot c (H (Fin.append x u))+D (Fin.append x u)
    simp only [block,H,D,head,tailEq,add_assoc]
  have clean := normalPair_sumCoordinatesOnWhere F e U H D form ψ nt h w keep
  have masks : (fun (_ z : Vec k n) b r ↦ b*r*(b+r)≠0 ∧ b*Y z+r*Y (z+h)≠0)=(fun _ z b r ↦ keep (e z).2 b r) := by
    funext q z b r
    change (_ ∧ _+r*(front (n:=d) (e (z+h)).2) 0≠0) = _
    rw [map_add]
    rfl
  rw [masks]
  change scalarPiece ψ F {z | (e z).2∈U} (fun _ z b r ↦ keep (e z).2 b r) h w=_
  rw [clean]
  let factor := (quadraticChar k ((-1)^a*G.det):ℂ)*(Fintype.card k:ℂ)^a
  conv_rhs => rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [←(splitEndpointCoordinates k t d).symm.toEquiv.sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have same (u : Vec k d) : Fin.append x u+(e h).2=Fin.append (x+p) (u+du) := by
    funext i
    cases i using Fin.addCases <;> simp only [Pi.add_apply,Fin.append_left,Fin.append_right] <;> rfl
  have reindex (u : Vec k d) : (splitEndpointCoordinates k t d).symm.toEquiv (x,u)=Fin.append x u := rfl
  have inOpen (y : Vec k t) (u : Vec k d) : Fin.append y u∈U ↔ y 0≠0 := by
    change (front (n:=d) (Fin.append y u)) 0≠0 ↔ _
    rw [head]
  simp only [reindex,H,D,keep,same,inOpen,head,tailEq,
    show normalCovector e w=v from rfl,show (e h).1=c from rfl,show tangentCovector e w=ell from rfl,
    dot_append (s:=t) (b:=d)]
  by_cases on : planeBase_nonzeroKeep p v x b r
  · have yes : ((x 0≠0 ∧ (x+p) 0≠0) ∧ b*r*(b+r)≠0 ∧ b*x 0+r*(x+p) 0≠0) ∧
        b • (x 0 • x)+r • ((x+p) 0 • (x+p))= -v := on
    simp only [ite_eq_left yes,ite_eq_left on]
    have gauss := planeBase_nonzeroCentreGauss G sym unit even ψ nt odd b r (x 0) (p 0) du (back (m:=t) ell)
      (b*eval x C+r*eval (x+p) C+r*dot c ((x+p) 0 • (x+p))+dot (front (n:=d) ell) x) on.1.2.2
    convert gauss using 1
    · apply Finset.sum_congr rfl
      intro u _
      apply congrArg ψ
      dsimp only [Pi.add_apply]
      ring
    · congr 1
      apply congrArg ψ
      have lin (y : Vec k t) : dot c (r • y)=r*dot c y := dotProduct_smul ..
      simp only [planeBase_nonzeroResidual,Pi.add_apply,lin]
      ring
  · have off : ¬(((x 0≠0 ∧ (x+p) 0≠0) ∧ b*r*(b+r)≠0 ∧ b*x 0+r*(x+p) 0≠0) ∧
        b • (x 0 • x)+r • ((x+p) 0 • (x+p))= -v) := on
    simp only [off,on,ite_false,Finset.sum_const_zero,mul_zero]

end DimensionGrowth
