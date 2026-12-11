/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryActiveResidualModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization

/-! A single bounded-norm integer preserves the geometric active model.
The four coefficients of the residual cubic and the chosen presentation
are existential geometric witnesses, including after reduction. -/

@[expose] public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

def activeSquareSystem {k : Type} [Field k] (M : NormalForms k 4 6) : Prop :=
  ∃ (c : k) (l : Vec k 3), (c≠0 ∨ l≠0) ∧ M=activeSquareNormal c l

private def squareOutputsOver {R : Type} [CommRing R] (i : Fin 6) : Poly R 4 :=
  rename Fin.succ (sixTernarySquare X i)

private def squareResidualOver {R : Type} [CommRing R] (v : Vec R 4) : Poly R 4 :=
  C (v 0)*X 0^3+X 0^2*(∑ i : Fin 4,C (Fin.cons 0 (Fin.tail v) i)*X i)

private theorem squareOutputsOver_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 6) :
    map φ (squareOutputsOver i)=squareOutputsOver i := by
  fin_cases i <;> simp [squareOutputsOver,sixTernarySquare]

private theorem squareResidualOver_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (v : Vec R 4) :
    map φ (squareResidualOver v)=squareResidualOver (φ ∘ v) := by
  have coeff (i : Fin 4) : φ (Fin.cons 0 (Fin.tail v) i)=Fin.cons 0 (Fin.tail (φ ∘ v)) i := by
    cases i using Fin.cases <;> simp [Fin.tail]
  simp [squareResidualOver,coeff]

private theorem squareResidualOver_eq {k : Type} [Field k] (v : Vec k 4) :
    squareResidualOver v=(activeSquareNormal (v 0) (Fin.tail v)).residual := rfl

private theorem activeSquareSystem_of_entries {k : Type} [Field k] (M : NormalForms k 4 6)
    (v : Vec k 4) (nz : v≠0) (outputs : ∀ i,M.outputs i=squareOutputsOver i)
    (residual : M.residual=squareResidualOver v) : activeSquareSystem M := by
  refine ⟨v 0,Fin.tail v,?_,?_⟩
  · by_contra! zero
    apply nz
    funext i
    cases i using Fin.cases with
    | zero => exact zero.1
    | succ j => exact congrFun zero.2 j
  · have eq : M.outputs=(activeSquareNormal (v 0) (Fin.tail v)).outputs := funext outputs
    have eq' := residual.trans (squareResidualOver_eq v)
    cases M
    cases eq
    cases eq'
    rfl

/-- Extending the canonical active system preserves the residual
coefficient and the nonzero covector test. -/
theorem activeSquareSystem_geometric {k : Type} [Field k] (c : k) (l : Vec k 3)
    (active : c≠0 ∨ l≠0) : activeSquareSystem (activeSquareNormal c l).geometricModel := by
  let φ := algebraMap k (Alg k)
  let v : Vec k 4 := Fin.cons c l
  apply activeSquareSystem_of_entries _ (φ ∘ v)
  · intro zero
    have vanish (i : Fin 4) : v i=0 := φ.injective ((congrFun zero i).trans φ.map_zero.symm)
    rcases active with nc | nl
    · exact nc (vanish 0)
    · exact nl (funext fun i ↦ vanish i.succ)
  · intro i
    exact squareOutputsOver_map φ i
  · change map φ (activeSquareNormal c l).residual=squareResidualOver (φ ∘ v)
    rw [←squareResidualOver_map]
    exact congrArg (map φ) (by simp [v,squareResidualOver_eq,Fin.tail_cons])

/-- The prescribed six integral quadrics, the polynomial identity for
the residual and the nonvanishing of at least one of its four
coefficients are all preserved by finitely many coefficient tests. -/
theorem activeSquare_systemTests : NormalSystemTests 4 6 (fun _ _ ↦ activeSquareSystem) := by
  intro R _ Q G
  let v : Fin 4 → Poly R 4 := X
  let diff (i : Fin 6) := Q i-squareOutputsOver i
  let rem : Poly (Poly R 4) 4 := map C G-squareResidualOver v
  let S := (Finset.univ.image v) ∪ rem.support.image rem.coeff
  let U := Finset.univ.biUnion (fun i : Fin 6 ↦ (diff i).support.image (diff i).coeff)
  obtain ⟨V,keep⟩ := polynomialFrame_specialization S
  refine ⟨U∪V,?_⟩
  rintro k l _ _ _ _ α β same M N old new before after ⟨c,w,active,rfl⟩
  let x : Vec k 4 := Fin.cons c w
  obtain ⟨y,tests⟩ := keep k l α β (fun a ha ↦ same a (Finset.mem_union_right _ ha)) x
  let α' := eval₂Hom α x
  let β' := eval₂Hom β y
  have nzy : y≠0 := by
    intro zero
    have van (i : Fin 4) : x i=0 := by
      have h := (tests (v i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).mpr
      simpa only [v,eval₂_X] using h (by simp [v,zero])
    rcases active with nc | nw
    · exact nc (van 0)
    · exact nw (funext fun i ↦ van i.succ)
  have equation {p : Type} [Field p] (ρ : R →+* p) (z : Vec p 4) :
      map (eval₂Hom ρ z) rem=map ρ G-squareResidualOver z := by
    have base : (eval₂Hom ρ z).comp C=ρ := RingHom.ext fun _ ↦ eval₂_C ..
    have vec : (eval₂Hom ρ z) ∘ v=z := funext fun i ↦ eval₂_X .. 
    rw [show rem=_ from rfl,map_sub,MvPolynomial.map_map,base,squareResidualOver_map,vec]
  have oldRem : map α' rem=0 := by
    rw [show α'=_ from rfl,equation,before,squareResidualOver_eq]
    simp [x,Fin.tail_cons]
  have newRem := coefficientTests rem α' β' (fun a ha ↦ tests a
    (Finset.mem_union_right _ (by simpa only [Finset.mem_image] using ha))) oldRem
  apply activeSquareSystem_of_entries N y nzy
  · intro i
    have original : map α (diff i)=0 := by
      rw [show diff i=_ from rfl,map_sub,squareOutputsOver_map,old]
      exact sub_self _
    have incoming := coefficientTests (diff i) α β (fun a ha ↦ same a (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,ha⟩))) original
    rw [show diff i=_ from rfl,map_sub,squareOutputsOver_map,new] at incoming
    exact sub_eq_zero.mp incoming
  · rw [show β'=_ from rfl,equation,after] at newRem
    exact sub_eq_zero.mp newRem

/-- The good prime works uniformly for all coefficients and all ambient
vertex dimensions over each fixed number field. -/
theorem activeSquare_reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → geomNormal g 4 6 activeSquareSystem →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l),
        ρ z≠0 → geoForm 3 (map ρ F) ∧ geomNormal (map ρ F) 4 6 activeSquareSystem := by
  obtain ⟨D,cert⟩ := normalPresentation_systemCertificate K n 4 6 _ activeSquare_systemTests
  refine ⟨D,?_⟩
  rintro F T big hom width g geo ⟨M,model,active⟩
  obtain ⟨z,nz,sz,keep⟩ := cert F T big hom width geo M model
  refine ⟨z,nz,sz,?_⟩
  intro l _ ρ good
  obtain ⟨integral,_,N,present,_,transfer⟩ := keep l ρ good
  exact ⟨integral,N,present,transfer active⟩

end DimensionGrowth
