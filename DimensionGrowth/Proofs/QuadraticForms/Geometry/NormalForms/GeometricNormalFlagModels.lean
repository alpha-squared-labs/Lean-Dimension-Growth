/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.GeometricPlaneHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricTransverseFlag

/-! A finite normal field realizes the transverse tensor and radical of
each member of a finite family of geometric flags simultaneously. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- In addition to the flag subspaces this realizes the transverse
covectors and quadratic forms. Equality with the full radical is
reflected by spanning the intermediate plane over the algebraic closure. -/
theorem normalFlags_commonField {K : Type} [Field K] {n : ℕ} {ι κ : Type} [Finite ι] [Finite κ]
    (F : Poly K n) (A S H : ι → Submodule (Alg K) (Vec (Alg K) n)) (R : ι → ℕ)
    (flags : ∀ i, normalFlag (geometric F) (A i) (S i) (H i) (R i)) (extra : κ → Alg K) :
    ∃ E : IntermediateField K (Alg K), FiniteDimensional K E ∧ Normal K E ∧ (∀ t, extra t ∈ E) ∧
      ∀ i, planeFieldExtension (Alg K) (planeFieldPoints E (A i)) = A i ∧
        planeFieldExtension (Alg K) (planeFieldPoints E (S i)) = S i ∧
        planeFieldExtension (Alg K) (planeFieldPoints E (H i)) = H i ∧
        normalFlag (MvPolynomial.map (algebraMap K E) F) (planeFieldPoints E (A i))
          (planeFieldPoints E (S i)) (planeFieldPoints E (H i)) (R i) := by
  classical
  choose y Q tensor using fun i ↦ (flags i).2.2.2
  let U (i : ι × Fin 3) := ![A i.1,S i.1,H i.1] i.2
  let scalars : κ ⊕ (ι × (Fin n ⊕ (Fin n × Fin n))) → Alg K :=
    Sum.elim extra fun a ↦ Sum.elim (y a.1) (fun t ↦ Q a.1 t.1 t.2) a.2
  obtain ⟨E,fd,normal,sc,planes⟩ := commonField_geometricPlanes K U scalars
  refine ⟨E,fd,normal,fun t ↦ sc (.inl t),?_⟩
  intro i
  have ae : planeFieldExtension (Alg K) (planeFieldPoints E (A i)) = A i := planes (i,0)
  have se : planeFieldExtension (Alg K) (planeFieldPoints E (S i)) = S i := planes (i,1)
  have he : planeFieldExtension (Alg K) (planeFieldPoints E (H i)) = H i := planes (i,2)
  refine ⟨ae,se,he,?_⟩
  let φ := E.val.toRingHom
  let Y (l : Fin n) : E := ⟨y i l,sc (.inr (i,.inl l))⟩
  let M := Matrix.of fun j l : Fin n ↦ (⟨Q i j l,sc (.inr (i,.inr (j,l)))⟩ : E)
  let F₀ := MvPolynomial.map (algebraMap K E) F
  have natural : MvPolynomial.map φ F₀ = geometric F := by
    rw [show F₀ = _ from rfl,MvPolynomial.map_map,show φ.comp (algebraMap K E) = algebraMap K (Alg K) from RingHom.ext E.val.commutes]
    rfl
  have evalF (x : Vec E n) (j) : φ (eval x (pderiv j F₀)) = eval (extendVec φ x) (pderiv j (geometric F)) := by
    simp only [← natural,pderiv_map,MvPolynomial.map_eval]; rfl
  have dt (x : Vec E n) : φ (dot Y x) = dot (y i) (extendVec φ x) := φ.map_dotProduct _ _
  have pm (x z : Vec E n) : φ (dot z (M *ᵥ x)) = dot (extendVec φ z) (Q i *ᵥ extendVec φ x) := by
    change φ (z ⬝ᵥ M *ᵥ x) = _
    rw [φ.map_dotProduct,show (φ ∘ (M *ᵥ x)) = M.map φ *ᵥ (φ ∘ x) from funext (φ.map_mulVec M x)]
    rfl
  obtain ⟨ny,symm,ker,grad,rad,dim⟩ := tensor i
  have ar := (planeFieldExtension_finrank (L := Alg K) (planeFieldPoints E (A i))).symm.trans (congrArg (fun W : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) W) ae)
  have sr := (planeFieldExtension_finrank (L := Alg K) (planeFieldPoints E (S i))).symm.trans (congrArg (fun W : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) W) se)
  have hr := (planeFieldExtension_finrank (L := Alg K) (planeFieldPoints E (H i))).symm.trans (congrArg (fun W : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) W) he)
  refine ⟨fun _ h ↦ (flags i).1 h,fun _ h ↦ (flags i).2.1 h,hr ▸ (flags i).2.2.1,Y,M,?_,?_,?_,?_,?_,?_⟩
  · intro zero
    apply ny
    funext j
    exact (congrArg φ (congrFun zero j)).trans φ.map_zero
  · exact Matrix.IsSymm.ext fun j l ↦ Subtype.ext (symm.apply j l)
  · ext x
    change extendVec φ x ∈ H i ↔ dot Y x = 0
    rw [show extendVec φ x ∈ H i ↔ dot (y i) (extendVec φ x) = 0 from Set.ext_iff.mp ker _,← dt]
    exact map_eq_zero_iff φ φ.injective
  · intro x hx j
    apply φ.injective
    rw [evalF,map_mul,show φ (quad M x) = _ from pm x x]
    exact grad _ hx _
  · ext x
    have adef : extendVec φ x ∈ A i ↔ extendVec φ x ∈ S i ∧
        ∀ z ∈ S i, dot z (Q i *ᵥ extendVec φ x) = 0 := Set.ext_iff.mp rad _
    change extendVec φ x ∈ A i ↔ extendVec φ x ∈ S i ∧ ∀ z ∈ planeFieldPoints E (S i), dot z (M *ᵥ x) = 0
    rw [adef]
    constructor
    · rintro ⟨xs,h⟩
      exact ⟨xs,fun z hz ↦ φ.injective (((pm x z).trans (h _ hz)).trans φ.map_zero.symm)⟩
    · rintro ⟨xs,h⟩
      refine ⟨xs,?_⟩
      let f := dotProductEquiv (Alg K) (Fin n) (Q i *ᵥ extendVec φ x)
      have van : S i ≤ LinearMap.ker f := by
        rw [← se]
        apply Submodule.span_le.mpr
        rintro _ ⟨z,hz,rfl⟩
        exact (dotProduct_comm _ _).trans ((pm x z).symm.trans ((congrArg φ (h z hz)).trans φ.map_zero))
      exact fun z hz ↦ (dotProduct_comm _ _).trans (van hz)
  · rw [ar,sr]; exact dim

/-- The transverse determinant on an actual geometric flag. No model
or field of definition is part of the hypotheses. -/
theorem geometricTransverse_overClosure (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (A S H : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
      F.IsHomogeneous 3 → F ≠ 0 → normalFlag (geometric F) A S H R →
      geometricPlaneHeight K A * (geometricPlaneHeight K H)^((R:ℝ)/2) ≤
        C*(coeffHeight F)^((R:ℝ)/2)*geometricPlaneHeight K S := by
  obtain ⟨C,pos,bound⟩ := geometricTransverseDeterminant K n
  refine ⟨C,pos,?_⟩
  intro F A S H R hom nz flag
  obtain ⟨E,fd,_,_,models⟩ := normalFlags_commonField F (fun _ : Unit ↦ A) (fun _ ↦ S) (fun _ ↦ H)
    (fun _ ↦ R) (fun _ ↦ flag) (fun _ : Empty ↦ 0)
  let _ : FiniteDimensional K E := fd
  let _ : NumberField E := NumberField.of_module_finite K E
  obtain ⟨ae,se,he,reduced⟩ := models ()
  rw [geometricPlaneHeight_eq A E ae,geometricPlaneHeight_eq H E he,geometricPlaneHeight_eq S E se]
  exact bound E F _ _ _ R hom nz reduced

end DimensionGrowth
