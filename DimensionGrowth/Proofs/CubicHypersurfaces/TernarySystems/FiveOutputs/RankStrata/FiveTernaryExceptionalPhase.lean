/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalChart
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree

/-! The phase in the original coefficient and linear frequencies on
the exceptional square-centre chart of the eight-variable endpoint estimates. -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

def squareCentreMixedCoefficient (c : Vec k 5) (p : Vec k 3) : k := c 3*p 0+c 4*p 1

/-- The phase after writing the two scalars as functions of s and y.
The arguments M,D,E are the three independent original linear frequency
coefficients; the residual coefficient is κ. -/
def squareCentrePhase (a μ δ κ M D E s y : k) : k :=
  δ*M*s*(s+1)/y+D*s+E*y-μ*M+
    κ*(squareCentreLeftScalar μ δ s y*(y+a*s)^3+squareCentreRightScalar μ δ s y*(y+a*(s+1))^3)

/-- No denominator involves an original frequency in this phase
identity, which retains the constant term −μM. -/
theorem fiveTernary_exceptionalPhase (p : Vec k 3) (c : Vec k 5) (l : Vec k 3)
    (μ δ κ s y : k) (hs : s≠0) (ht : s+1≠0) (hy : y≠0) :
    let x := squareCentreEndpointPoint p s y
    let b := squareCentreLeftScalar μ δ s y
    let r := squareCentreRightScalar μ δ s y
    let M := dot c (ternarySquareCentreMap p)
    let L := squareCentreMixedCoefficient c p
    r*dot c (ternarySquareCentreMap (x+p))+dot l x+κ*(b*(x 2)^3+r*((x+p) 2)^3)=
      squareCentrePhase (p 2) μ δ κ M (dot l p-μ*M+δ*L) (l 2-μ*L) s y := by
  dsimp only
  have value (t : k) : dot c (ternarySquareCentreMap (squareCentreEndpointPoint p t y))=
      t^2*dot c (ternarySquareCentreMap p)+t*y*squareCentreMixedCoefficient c p := by
    simp [dot,ternarySquareCentreMap,squareCentreEndpointPoint,squareCentreMixedCoefficient,Fin.sum_univ_succ]
    ring
  have linear : dot l (squareCentreEndpointPoint p s y)=s*dot l p+l 2*y := by
    simp [dot,squareCentreEndpointPoint,Fin.sum_univ_succ]
    ring
  rw [squareCentreEndpointPoint_add,value,linear]
  change _+_+κ*(_*(y+p 2*s)^3+_*(y+p 2*(s+1))^3)=_
  unfold squareCentrePhase
  apply congrArg (fun z : k ↦ z+κ*(_*(y+p 2*s)^3+_*(y+p 2*(s+1))^3))
  unfold squareCentreRightScalar
  field_simp
  ring

/-- Clearing y s(s+1) expresses the phase by a single polynomial.
This formula also defines the numerator over a polynomial ring. -/
def squareCentrePhaseNumerator {R : Type*} [CommRing R] (a μ δ κ M D E s y : R) : R :=
  δ*M*s^2*(s+1)^2+y*s*(s+1)*(D*s+E*y-μ*M)+
    κ*((μ*y-(s+1)*δ)*(s+1)*(y+a*s)^3+(-μ*y+s*δ)*s*(y+a*(s+1))^3)

theorem squareCentrePhase_fraction (a μ δ κ M D E s y : k) (hs : s≠0) (ht : s+1≠0) (hy : y≠0) :
    squareCentrePhase a μ δ κ M D E s y=squareCentrePhaseNumerator a μ δ κ M D E s y/(y*s*(s+1)) := by
  unfold squareCentrePhase squareCentrePhaseNumerator squareCentreLeftScalar squareCentreRightScalar
  field_simp
  ring

/-- At s=0 the residue of the simple pole is κ y²(μy−δ). -/
theorem squareCentrePhaseNumerator_zero {R : Type*} [CommRing R] (a μ δ κ M D E y : R) :
    squareCentrePhaseNumerator a μ δ κ M D E 0 y=y*(κ*y^2*(μ*y-δ)) := by
  simp [squareCentrePhaseNumerator]
  ring

def squareCentrePhaseCoefficientMap (p : Vec k 3) (μ δ : k) : Vec k (5+3) →ₗ[k] Vec k 3 where
  toFun z :=
    let M := dot (front z) (ternarySquareCentreMap p)
    let L := squareCentreMixedCoefficient (front z) p
    ![M,dot (back z) p-μ*M+δ*L,back z 2-μ*L]
  map_add' x y := by
    funext i;fin_cases i <;> simp [dot,front,back,squareCentreMixedCoefficient,Fin.sum_univ_succ] <;> ring
  map_smul' s x := by
    funext i;fin_cases i <;> simp [dot,front,back,squareCentreMixedCoefficient,Fin.sum_univ_succ] <;> ring

/-- The three coefficients are independent on the eight original
frequencies, for each nonzero binary displacement. -/
theorem fiveTernary_exceptionalPhaseCoefficient_onto (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0) (μ δ : k) :
    Function.Surjective (squareCentrePhaseCoefficientMap p μ δ) := by
  intro t
  have read (c : Vec k 5) (l : Vec k 3) :
      squareCentrePhaseCoefficientMap p μ δ (Fin.append c l)=
      ![dot c (ternarySquareCentreMap p),dot l p-μ*dot c (ternarySquareCentreMap p)+δ*squareCentreMixedCoefficient c p,
        l 2-μ*squareCentreMixedCoefficient c p] := by
    change ![_,_,_]=_
    rw [show front (Fin.append c l)=c from funext (Fin.append_left c l),
      show back (Fin.append c l)=l from funext (Fin.append_right c l)]
  rcases P with np|np
  · refine ⟨Fin.append ![t 0/p 0^2,0,0,0,0] ![(t 1+μ*t 0-t 2*p 2)/p 0,0,t 2],?_⟩
    rw [read]
    funext i;fin_cases i <;> simp [dot,squareCentreMixedCoefficient,ternarySquareCentreMap,Fin.sum_univ_succ,np]
  · refine ⟨Fin.append ![0,0,t 0/p 1^2,0,0] ![0,(t 1+μ*t 0-t 2*p 2)/p 1,t 2],?_⟩
    rw [read]
    funext i;fin_cases i <;> simp [dot,squareCentreMixedCoefficient,ternarySquareCentreMap,Fin.sum_univ_succ,np]

/-- Vanishing of all three linear frequency coefficients has codimension
three on the original eight-frequency space. -/
theorem fiveTernary_exceptionalPhaseCoefficient_codim [Infinite k] (p : Vec k 3)
    (P : p 0≠0 ∨ p 1≠0) (μ δ : k) :
    codimAtLeast {z | squareCentrePhaseCoefficientMap p μ δ z=0} 3 := by
  let L := squareCentrePhaseCoefficientMap p μ δ
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (fiveTernary_exceptionalPhaseCoefficient_onto p P μ δ),finrank_top,
    finrank_fin_fun,finrank_fin_fun] at dim
  have cap : affineDim (L.ker : Set (Vec k (5+3)))≤5 := (subspace_affineDim L.ker).le.trans
    (by exact_mod_cast (show finrank k L.ker≤5 by omega))
  exact Or.inr ⟨by decide,cap⟩

end DimensionGrowth
