/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadricImageRelation
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteStableProjective
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.FiniteProjectiveBaseSpecialization

/-! At good primes retain the three independent combinations and their
common binary-square presentation by transferring the same polynomial
coefficient identities and output minor. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.FiniteBaseQuadricRuling

private def form {R : Type} [CommRing R] (a : Vec R 4) : Poly R 4 := ∑ j,C (a j)*X j

private def errors {R : Type} [CommRing R] (Q : Fin 4 → Poly R 4) (A : Matrix (Fin 3) (Fin 4) R)
    (s : R) (a b : Vec R 4) (i : Fin 3) : Poly R 4 :=
  (∑ j,C (A i j)*Q j)-(![C s*form a^2,C s*form a*form b,C s*form b^2] i)

private theorem errors_map {R L : Type} [CommRing R] [CommRing L] (g : R →+* L)
    (Q : Fin 4 → Poly R 4) (A : Matrix (Fin 3) (Fin 4) R) (s : R) (a b : Vec R 4) (i : Fin 3) :
    map g (errors Q A s a b i)=errors (map g ∘ Q) (A.map g) (g s) (g ∘ a) (g ∘ b) i := by
  have linear (v : Vec R 4) : map g (form v)=form (g ∘ v) := by simp [form]
  fin_cases i <;> simp [errors,map_sum,linear,Matrix.map_apply]

private theorem binarySquare_iff {k : Type} [Field k] (M : NormalForms k 4 4) :
    M.hasBinarySquareOutputs ↔ ∃ (A : Matrix (Fin 3) (Fin 4) k) (s : k) (a b : Vec k 4),
      A.rank=3 ∧ s≠0 ∧ ∀ i,errors M.outputs A s a b i=0 := by
  have ranks (A : Matrix (Fin 3) (Fin 4) k) : LinearIndependent k A.row ↔ A.rank=3 := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Matrix.finrank_span_range_row]
    exact eq_comm
  constructor
  · rintro ⟨c,s,F,G,ci,ns,hF,hG,q₀,q₁,q₂⟩
    obtain ⟨a,rfl⟩ := homogeneous_one hF
    obtain ⟨b,rfl⟩ := homogeneous_one hG
    refine ⟨c,s,a,b,(ranks c).mp ci,ns,?_⟩
    intro i
    simp only [Function.comp_apply,Fintype.linearCombination_apply,smul_eq_C_mul] at q₀ q₁ q₂
    fin_cases i <;> apply sub_eq_zero.mpr <;> assumption
  rintro ⟨A,s,a,b,r,nz,eq⟩
  have linear (v : Vec k 4) : (form v).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun j _ ↦ (isHomogeneous_X k j).C_mul _)
  refine ⟨A,s,form a,form b,(ranks A).mpr r,nz,linear a,linear b,?_,?_,?_⟩
  all_goals change Fintype.linearCombination k M.outputs _ = _
  all_goals rw [Fintype.linearCombination_apply]; simp only [smul_eq_C_mul]
  · exact sub_eq_zero.mp (eq 0)
  · exact sub_eq_zero.mp (eq 1)
  · exact sub_eq_zero.mp (eq 2)

/-- A single coefficient test for the finite-base quadratic cone over
any two algebraically closed fields. The witnesses may vary at reduction. -/
theorem outputTests : NormalOutputTests 4 4 (fun _ _ M ↦ M.base.Finite ∧ M.hasBinarySquareOutputs) := by
  intro R _ Q
  obtain ⟨V,finite⟩ := finiteProjectiveBase_reductionTests Q
  let I := ((Fin 3 × Fin 4) ⊕ (Fin 2 × Fin 4)) ⊕ Unit
  let e := Fintype.equivFin I
  let m := Fintype.card I
  let A : Matrix (Fin 3) (Fin 4) (Poly R m) := Matrix.of fun i j ↦ X (e (Sum.inl (Sum.inl (i,j))))
  let B (i : Fin 2) (j : Fin 4) : Poly R m := X (e (Sum.inl (Sum.inr (i,j))))
  let s : Poly R m := X (e (Sum.inr ()))
  let P (i : Fin 3) := errors (fun j ↦ map (C : R →+* Poly R m) (Q j)) A s (B 0) (B 1) i
  let coeffs (i : Fin 3) := (P i).support.image (P i).coeff
  obtain ⟨D,rank⟩ := determinantFrame_rankTests A 3
  let S := insert s (D∪Finset.univ.biUnion coeffs)
  obtain ⟨U,keep⟩ := polynomialFrame_specialization S
  refine ⟨V∪U,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new ⟨fin,sq⟩
  refine ⟨finite k l φ ψ (fun c h ↦ same _ (Finset.mem_union_left _ h)) M N
    (fun i ↦ (old i).symm) (fun i ↦ (new i).symm) fin,?_⟩
  obtain ⟨c,t,a,b,rc,nt,eq⟩ := (binarySquare_iff M).mp sq
  let parms : I → k := Sum.elim (Sum.elim (fun ij ↦ c ij.1 ij.2) (fun ij ↦ ![a,b] ij.1 ij.2)) (fun _ ↦ t)
  let x := parms ∘ e.symm
  let α := eval₂Hom φ x
  have first : A.map α=c := by ext i j;simp [A,α,x,parms]
  have xs : α s=t := by simp [α,s,x,parms]
  have xa : α ∘ B 0=a := by funext j;simp [α,B,x,parms]
  have xb : α ∘ B 1=b := by funext j;simp [α,B,x,parms]
  obtain ⟨y,tests⟩ := keep k l φ ψ (fun d h ↦ same _ (Finset.mem_union_right _ h)) x
  let β := eval₂Hom ψ y
  have agrees (w) (hw : w∈S) : α w=0 ↔ β w=0 := tests w hw
  have val {K : Type} [Field K] (g : R →+* K) (z : Vec K m) (i) :
      let η := eval₂Hom g z
      map η (P i)=errors (fun j ↦ map g (Q j)) (A.map η) (η s) (η ∘ B 0) (η ∘ B 1) i := by
    intro η
    rw [show P i=_ from rfl,errors_map]
    have base : η.comp C=g := RingHom.ext fun r ↦ eval₂_C ..
    exact congrArg (fun J ↦ errors J _ _ _ _ i) (funext fun j ↦ (MvPolynomial.map_map ..).trans (congrArg (fun h ↦ MvPolynomial.map h (Q j)) base))
  have rankNew := rank k l α β (fun u hu ↦ agrees _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)))
  apply (binarySquare_iff N).mpr
  refine ⟨A.map β,β s,β ∘ B 0,β ∘ B 1,rankNew.mp (first ▸ rc),fun h ↦ nt (xs ▸ (agrees s (Finset.mem_insert_self ..)).mpr h),?_⟩
  intro i
  have source : map α (P i)=0 := by
    rw [show α=eval₂Hom φ x from rfl,val,show A.map (eval₂Hom φ x)=c from first,xs,xa,xb,show (fun j ↦ map φ (Q j))=M.outputs from funext old]
    exact eq i
  have target := coefficientTests (P i) α β (fun u hu ↦ agrees _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simpa only [coeffs,Finset.mem_image] using hu⟩)))) source
  rw [show β=eval₂Hom ψ y from rfl,val,show (fun j ↦ map ψ (Q j))=N.outputs from funext new] at target
  exact target

/-- One nonzero algebraic integer of controlled norm retains the finite
base and the complete binary-square block at every prime avoiding it. -/
theorem reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let F₀ := map (algebraMap (𝓞 K) K) F
      geoForm 3 F₀ → ∀ M : NormalForms (Alg K) 4 4, M.hasModel (geometric F₀) →
      M.base.Finite → M.hasBinarySquareOutputs →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z≠0 →
          let G := map ρ F
          geoForm 3 G ∧ effective G=effective F₀ ∧
          ∃ N : NormalForms (Alg l) 4 4, N.hasModel (geometric G) ∧ N.base.Finite ∧ N.hasBinarySquareOutputs := by
  obtain ⟨D,cert⟩ := normalPresentation_outputCertificate K n 4 4 _ outputTests
  refine ⟨D,?_⟩
  rintro F T large hom width F₀ geo M model finite square
  obtain ⟨z,nz,size,keep⟩ := cert F T large hom width geo M model
  refine ⟨z,nz,size,?_⟩
  intro l _ ρ good
  obtain ⟨integral,eff,N,present,_,frame⟩ := keep l ρ good
  exact ⟨integral,eff,N,present,frame ⟨finite,square⟩⟩

end DimensionGrowth.FiniteBaseQuadricRuling
