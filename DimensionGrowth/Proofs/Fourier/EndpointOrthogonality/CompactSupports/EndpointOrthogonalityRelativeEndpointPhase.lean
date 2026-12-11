/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityIncidenceProduct
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Over each chart ring the original free-variable phase is a single
relative polynomial. On its zero stratum the torsor is a product, and
on a pivot stratum it is the standard Artin–Schreier line over all the
remaining coordinates. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

/-- All free variables are retained as polynomial variables over the
base of normal coordinates and residue scalars. -/
def freeVariablePolynomial (h l : Vec k n) : Poly (Poly (Alg k) (t+2)) f :=
  (∑ i : Fin f,X i * C (E.freeCoefficientPolynomial h l i))+C (E.scalarSlicePolynomial h l 0)

theorem freeVariablePolynomial_eval (h l : Vec k n) (pair : Bool) (z : Vec (Alg k) (t+2))
    (a : Vec (Alg k) f) :
    eval₂ (eval z) a (E.freeVariablePolynomial h l)=(E.originalScalarPhase h l pair).value 0 (E.scalarLift a z) := by
  rw [E.scalarLift_value]
  unfold freeVariablePolynomial
  change eval₂Hom (eval z) a _=_
  simp only [map_add,map_sum,map_mul,eval₂Hom_X',eval₂Hom_C,freeCoefficientPolynomial_eval,
    E.scalarSlicePolynomial_eval,E.scalarLift_value h l true]
  simp [dot,Endpoint.reduced]

/-- The simultaneous zero-coefficient stratum, scheme-theoretically
over the chart ring with the mask's actual inequations inverted. -/
theorem incidenceChart_coverProduct [Fintype k] (h l : Vec k n) (D : Chart (Alg k) (t+2)) :
    let φ := chartMap (incidenceChart D (E.freeCoefficientPolynomial h l))
    let r := φ (E.scalarSlicePolynomial h l 0)
    let p := map φ (E.freeVariablePolynomial h l)
    ∃ e : ArtinSchreierTwist.Cover k p ≃+* Poly (ArtinSchreierTwist.Cover k r) f,
      (∀ b,e (AdjoinRoot.of (ArtinSchreierTwist.equation k p) b)=map (AdjoinRoot.of (ArtinSchreierTwist.equation k r)) b) ∧
      e (ArtinSchreierTwist.generator k p)=C (ArtinSchreierTwist.generator k r) ∧
      ∀ [Algebra k (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] (s : k),
        e.toRingHom.comp (ArtinSchreierTwist.deck k p s).val=
          (map (ArtinSchreierTwist.deck k r s).val).comp e.toRingHom := by
  intro φ r p
  let v := E.freeCoefficientPolynomial h l
  have zero (i : Fin f) : φ (v i)=0 :=
    chartMap_equation (incidenceChart D v) (by simp [incidenceChart])
  have eq : p=C r := by
    change map φ ((∑ i : Fin f,X i*C (v i))+C _)=C r
    simp [zero,r]
  generalize p' : p=P
  have same : P=C r := p'.symm.trans eq
  rw [same]
  obtain ⟨e,base,root⟩ := ArtinSchreierTwist.endpointIncidence_affineProduct k f r
  exact ⟨e,base,root,fun s ↦ ArtinSchreierTwist.endpointIncidence_affineProductDeck k f r e base root s⟩

end DimensionGrowth.Endpoint
namespace DimensionGrowth.EndpointOrthogonality
open MvPolynomial
variable {A : Type} [CommRing A] {f : ℕ}

/-- Regard the pivot as the outer polynomial coordinate. -/
def freePivotEquiv (i : Fin f) :
    Poly A f ≃ₐ[A] Polynomial (MvPolynomial {j : Fin f // j≠i} A) :=
  (renameEquiv A (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft A _)

theorem freePivotEquiv_linear (i : Fin f) (v : Fin f → A) (r : A) :
    freePivotEquiv i ((∑ j : Fin f,X j*C (v j))+C r)=
      Polynomial.C (C (v i))*Polynomial.X+
      Polynomial.C ((∑ j : {j : Fin f // j≠i},X j*C (v j))+C r) := by
  let e := Equiv.optionSubtypeNe i
  let u := freePivotEquiv (A:=A) i
  have coeff (a : A) : u (C a)=Polynomial.C (C a) := by simp [u,freePivotEquiv]
  have axis (o : Option {j : Fin f // j≠i}) : u (X (e o))=optionEquivLeft A _ (X o) := by
    change optionEquivLeft A _ (rename e.symm (X (e o)))=_
    rw [rename_X,e.symm_apply_apply]
  change u _=_
  rw [←e.sum_comp (fun j ↦ X j*C (v j)),map_add,map_sum,coeff]
  simp only [map_mul,axis,coeff,Fintype.sum_option,optionEquivLeft_X_none,optionEquivLeft_X_some,
    e,Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,map_add,map_sum,map_mul]
  ring

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality ArtinSchreierTwist
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)

/-- On the relative pivot chart the full phase torsor is the standard
Artin–Schreier line over the chart and every remaining free variable.
The affine coordinate change commutes with the action of the deck group. -/
theorem unitChart_coverLine (h l : Vec k n) (D : Chart (Alg k) (t+2)) (i : Fin f) :
    let U := unitChart D (E.freeCoefficientPolynomial h l) i
    let φ := chartMap U
    let A := MvPolynomial {j : Fin f // j≠i} (chartRing U)
    let p := freePivotEquiv i (map φ (E.freeVariablePolynomial h l))
    ∃ (u : Aˣ) (r : A),p=Polynomial.C (u:A)*Polynomial.X+Polynomial.C r ∧
      ∃ e : Cover k (Polynomial.X : Polynomial A) ≃+* Cover k p,
        (∀ b : Polynomial A, e (AdjoinRoot.of (equation k Polynomial.X) b)=
          AdjoinRoot.of (equation k p) (endpointAffineParameter u r b)) ∧
        e (generator k Polynomial.X)=generator k p ∧
        ∀ [Algebra k A] (s : k), e.toRingHom.comp (deck k Polynomial.X s).val=(deck k p s).val.comp e.toRingHom := by
  intro U φ A p
  let v := E.freeCoefficientPolynomial h l
  let r : A := (∑ j : {j : Fin f // j≠i},X j*C (φ (v j)))+C (φ (E.scalarSlicePolynomial h l 0))
  have unit : IsUnit (C (φ (v i)) : A) :=
    (chartMap_inequation U (P:=v i) (by simp [U,v,unitChart])).map (C : chartRing U →+* A)
  obtain ⟨u,hu⟩ := unit
  have eq : p=Polynomial.C (u:A)*Polynomial.X+Polynomial.C r := by
    change freePivotEquiv i (map φ ((∑ j : Fin f,X j*C (v j))+C (E.scalarSlicePolynomial h l 0)))=_
    simp only [map_add,map_sum,map_mul,map_X,map_C,hu]
    simpa only [map_add,map_sum,map_mul,r] using
      freePivotEquiv_linear i (fun j ↦ φ (v j)) (φ (E.scalarSlicePolynomial h l 0))
  refine ⟨u,r,eq,?_⟩
  generalize ab : p=P
  have same := ab.symm.trans eq
  rw [same]
  obtain ⟨e,base,root⟩ := endpointAffineParameter_cover k u r
  exact ⟨e,base,root,fun s ↦ endpointAffineParameter_coverDeck k u r e base root s⟩

end DimensionGrowth.Endpoint
