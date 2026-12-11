/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinaryOutputChart
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ChartWithoutCounterexample
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate

/-! A fixed finite set of tests preserves single nonsingular output on
the named hyperplane, in both directions, across geometric fibres. -/

public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

private theorem singleOutputChart_tests {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) (a : Vec R n) (j : Fin n) :
    ∃ H : Finset R,∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l),(∀ t∈H,φ t=0 ↔ ψ t=0) →
      ((∃ P : SingleOutputFrame k n,((∀ i,P.tests (φ ∘ a) i=0) ∧ P.openValue (φ ∘ a) j≠0) ∧
        ¬∃ d x,(∀ i,P.arguments (φ ∘ a) d x i=0) ∧ P.errorValue (MvPolynomial.map φ F) d x≠0) ↔
       (∃ P : SingleOutputFrame l n,((∀ i,P.tests (ψ ∘ a) i=0) ∧ P.openValue (ψ ∘ a) j≠0) ∧
        ¬∃ d x,(∀ i,P.arguments (ψ ∘ a) d x i=0) ∧ P.errorValue (MvPolynomial.map ψ F) d x≠0)) := by
  classical
  let p := Fintype.card (SingleOutputIndex n)
  let e := Fintype.equivFin (SingleOutputIndex n)
  let e₀ := Fintype.equivFin SingleOutputTests
  let e₁ := Fintype.equivFin SingleOutputArguments
  let A := Poly R p
  let A' := Poly A (n+n)
  let c : R →+* A := C
  let c' : A →+* A' := C
  let P : SingleOutputFrame A n := SingleOutputFrame.read (X ∘ e)
  let G := P.tests (c ∘ a) ∘ e₀.symm
  let u := P.openValue (c ∘ a) j
  let d : Vec A' n := front X
  let x : Vec A' n := back X
  let Z := P.map c'
  let W := Z.arguments (c' ∘ c ∘ a) d x ∘ e₁.symm
  let v := Z.errorValue (MvPolynomial.map c' (MvPolynomial.map c F)) d x
  obtain ⟨H,test⟩ := chartWithoutCounterexample_reductionTests u G v W
  have decode {k : Type} [Field k] (φ : R →+* k) :
      (∃ y : Vec k p,((∀ i,eval₂ φ y (G i)=0) ∧ eval₂ φ y u≠0) ∧
        ¬∃ z : Vec k (n+n),(∀ i,eval₂ (eval₂Hom φ y) z (W i)=0) ∧ eval₂ (eval₂Hom φ y) z v≠0) ↔
      ∃ L : SingleOutputFrame k n,((∀ i,L.tests (φ ∘ a) i=0) ∧ L.openValue (φ ∘ a) j≠0) ∧
        ¬∃ d x,(∀ i,L.arguments (φ ∘ a) d x i=0) ∧ L.errorValue (MvPolynomial.map φ F) d x≠0 := by
    let frame (y : Vec k p) := SingleOutputFrame.read (y ∘ e)
    have covers (L : SingleOutputFrame k n) : ∃ y,frame y=L := by
      refine ⟨L.entries ∘ e.symm,?_⟩
      have id : (L.entries ∘ e.symm) ∘ e=L.entries := funext fun i ↦ congrArg L.entries (e.symm_apply_apply i)
      change SingleOutputFrame.read ((L.entries ∘ e.symm) ∘ e)=L
      rw [id,L.read_entries]
    have per (y : Vec k p) :
        (((∀ i,eval₂ φ y (G i)=0) ∧ eval₂ φ y u≠0) ∧
          ¬∃ z : Vec k (n+n),(∀ i,eval₂ (eval₂Hom φ y) z (W i)=0) ∧ eval₂ (eval₂Hom φ y) z v≠0) ↔
        (((∀ i,(frame y).tests (φ ∘ a) i=0) ∧ (frame y).openValue (φ ∘ a) j≠0) ∧
          ¬∃ d x,(∀ i,(frame y).arguments (φ ∘ a) d x i=0) ∧ (frame y).errorValue (MvPolynomial.map φ F) d x≠0) := by
      let α := eval₂Hom φ y
      have base : α.comp c=φ := RingHom.ext (fun _ ↦ eval₂_C ..)
      have normal : α ∘ c ∘ a=φ ∘ a := funext (fun i ↦ RingHom.congr_fun base (a i))
      have fy : P.map α=frame y := by
        rw [show P=_ from rfl,SingleOutputFrame.map_read]
        exact congrArg SingleOutputFrame.read (funext fun i ↦ eval₂_X ..)
      have out (i) : eval₂ φ y (G i)=(frame y).tests (φ ∘ a) (e₀.symm i) := by
        change α (P.tests (c ∘ a) (e₀.symm i))=_
        rw [SingleOutputFrame.tests_map,fy,normal]
      have unit : eval₂ φ y u=(frame y).openValue (φ ∘ a) j := by
        change α (P.openValue (c ∘ a) j)=_
        rw [SingleOutputFrame.openValue_map,fy,normal]
      have outer : (∀ i,eval₂ φ y (G i)=0) ↔ ∀ i,(frame y).tests (φ ∘ a) i=0 := by
        simp only [out]
        exact ⟨fun h i ↦ by simpa only [Equiv.symm_apply_apply] using h (e₀ i),fun h i ↦ h (e₀.symm i)⟩
      rw [unit,outer,and_congr_right_iff]
      intro _
      apply not_congr
      have lookup (z : Vec k (n+n)) :
          ((∀ i,eval₂ α z (W i)=0) ∧ eval₂ α z v≠0) ↔
          (∀ i,(frame y).arguments (φ ∘ a) (front z) (back z) i=0) ∧
            (frame y).errorValue (MvPolynomial.map φ F) (front z) (back z)≠0 := by
        let β := eval₂Hom α z
        have extend : β.comp c'=α := RingHom.ext (fun _ ↦ eval₂_C ..)
        have composition : (β.comp c').comp c=φ := extend ▸ base
        have normal' : β ∘ c' ∘ c ∘ a=φ ∘ a := funext (fun i ↦ RingHom.congr_fun composition (a i))
        have frame' : Z.map β=frame y := by rw [show Z=_ from rfl,SingleOutputFrame.map_map,extend,fy]
        have dir : β ∘ d=front z := funext (fun i ↦ eval₂_X ..)
        have pt : β ∘ x=back z := funext (fun i ↦ eval₂_X ..)
        have values (i) : eval₂ α z (W i)=(frame y).arguments (φ ∘ a) (front z) (back z) (e₁.symm i) := by
          change β (Z.arguments (c' ∘ c ∘ a) d x (e₁.symm i))=_
          rw [SingleOutputFrame.arguments_map,frame',dir,pt,normal']
        have result : eval₂ α z v=(frame y).errorValue (MvPolynomial.map φ F) (front z) (back z) := by
          change β (Z.errorValue _ d x)=_
          rw [SingleOutputFrame.errorValue_map,frame',dir,pt,MvPolynomial.map_map,MvPolynomial.map_map,composition]
        rw [result,and_congr_left_iff]
        intro _
        simp only [values]
        exact ⟨fun h i ↦ by simpa only [Equiv.symm_apply_apply] using h (e₁ i),fun h i ↦ h (e₁.symm i)⟩
      constructor
      · rintro ⟨z,h⟩
        exact ⟨front z,back z,(lookup z).mp h⟩
      · rintro ⟨d,x,h⟩
        have l : front (Fin.append d x)=d := funext (fun _ ↦ Fin.append_left ..)
        have r : back (Fin.append d x)=x := funext (fun _ ↦ Fin.append_right ..)
        exact ⟨Fin.append d x,(lookup _).mpr (by rwa [l,r])⟩
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨frame y,(per y).mp hy⟩
    · rintro ⟨L,hL⟩
      obtain ⟨y,eq⟩ := covers L
      exact ⟨y,(per y).mpr (eq.symm ▸ hL)⟩
  exact ⟨H,fun k l _ _ _ _ φ ψ same ↦ (decode φ).symm.trans ((test k l φ ψ same).trans (decode ψ))⟩

/-- Over algebraically closed specializations, the existence of a single
nonsingular output on this fixed normal is preserved by finitely many
tests in the coefficient ring. -/
theorem oneBinaryOutput_reductionTests {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) (a : Vec R n) :
    ∃ T : Finset R,∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l),(∀ t∈T,φ t=0 ↔ ψ t=0) →
      (hasOneBinaryOutput (MvPolynomial.map φ F) (dotProductEquiv k (Fin n) (φ ∘ a)).ker ↔
       hasOneBinaryOutput (MvPolynomial.map ψ F) (dotProductEquiv l (Fin n) (ψ ∘ a)).ker) := by
  choose T tests using fun j ↦ singleOutputChart_tests F a j
  refine ⟨Finset.univ.biUnion T,?_⟩
  intro k l _ _ _ _ φ ψ same
  rw [hasOneBinaryOutput_iff_frame,hasOneBinaryOutput_iff_frame]
  exact exists_congr (fun j ↦ tests j k l φ ψ (fun t ht ↦ same t (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ht⟩)))

/-- One bounded algebraic integer preserves, in both directions, a single
nonsingular binary output on a specified integral normal, including when
the quotient and its form are defined only over algebraic closures. -/
theorem oneBinaryOutput_reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ,∀ (F : Poly (𝓞 K) n) (a : Vec (𝓞 K) n) (T : ℝ),2≤T → F.totalDegree≤3 →
      (∀ d∈F.support,integralWidth (F.coeff d : K) T) → (∀ i,integralWidth (a i : K) T) →
      let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k),ρ z≠0 →
        let r := (algebraMap k (Alg k)).comp ρ
        (hasOneBinaryOutput (MvPolynomial.map r F) (dotProductEquiv (Alg k) (Fin n) (r ∘ a)).ker ↔
         hasOneBinaryOutput (MvPolynomial.map g F) (dotProductEquiv (Alg K) (Fin n) (g ∘ a)).ker) := by
  let E := AffineTerms n 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun i : E ↦ (X ((e i).castAdd n) : Poly ℤ (p+n)))
  let b (i : Fin n) : Poly ℤ (p+n) := X (i.natAdd p)
  obtain ⟨S,tests⟩ := oneBinaryOutput_reductionTests P b
  obtain ⟨D,cert⟩ := tests_normProduct K S
  refine ⟨D,?_⟩
  intro F a T big degree hF ha g
  let t := Fin.append (fun j : Fin p ↦ F.coeff (e.symm j).val) a
  let θ := (aeval t : Poly ℤ (p+n) →ₐ[ℤ] 𝓞 K).toRingHom
  have poly : MvPolynomial.map θ P=F := by
    rw [show P=_ from rfl,map_affineFromCoefficients]
    simpa [t,θ,Function.comp_def] using (affineFromCoefficients_recover F degree)
  have normal : θ ∘ b=a := by ext i; simp [b,θ,t]
  have width (i : Fin (p+n)) : integralWidth (t i : K) T := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [t,Fin.append_left]
      by_cases h : (e.symm j).val ∈ F.support
      · exact hF _ h
      rw [notMem_support_iff.mp h]
      exact ⟨isIntegral_zero,fun v ↦ by simp [Module.finrank_pos.ne',(by linarith : 0≤T)]⟩
    · simpa only [t,Fin.append_right] using ha j
  obtain ⟨z,nz,norm,preserve⟩ := cert T t big width
  refine ⟨z,nz,norm,?_⟩
  intro k _ ρ retained r
  have inject : Function.Injective g := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
  have agree (s) (hs : s∈S) : (r.comp θ) s=0 ↔ (g.comp θ) s=0 := by
    change algebraMap k (Alg k) (ρ (θ s))=0 ↔ g (θ s)=0
    rw [map_eq_zero_iff _ inject,map_eq_zero_iff _ (algebraMap k (Alg k)).injective]
    exact preserve (RingHom.ker ρ) retained s hs
  have fg : MvPolynomial.map (g.comp θ) P=MvPolynomial.map g F := by rw [←MvPolynomial.map_map,poly]
  have fr : MvPolynomial.map (r.comp θ) P=MvPolynomial.map r F := by rw [←MvPolynomial.map_map,poly]
  have ag : (g.comp θ) ∘ b=g ∘ a := congrArg (g ∘ ·) normal
  have ar : (r.comp θ) ∘ b=r ∘ a := congrArg (r ∘ ·) normal
  simpa only [ag,ar,fg,fr] using tests (Alg k) (Alg K) (r.comp θ) (g.comp θ) agree

end DimensionGrowth
