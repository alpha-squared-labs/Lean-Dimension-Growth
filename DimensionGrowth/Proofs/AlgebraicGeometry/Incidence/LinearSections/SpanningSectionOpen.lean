/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SpanningSecantSections
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ContainedSpacePluckerIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary

/-! The spanning sections detected by a tuple of independent points
form a constructible family. Density gives one principal open on which
all graphs cut out spanning point sets. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n r s c d : ℕ}

/-- A dense constructible subset of affine space contains a nonempty
principal open. Each chart either contains such an open or is contained
in the zero set of a single nonzero polynomial. -/
theorem principalOpen_of_denseConstructible {U : Set (Vec k n)} (construct : ∃ b, complexity U b)
    (dense : ∀ A : Poly k n, A≠0 → ∃ x∈U, eval x A≠0) :
    ∃ A : Poly k n, A≠0 ∧ ∀ x, eval x A≠0 → x∈U := by
  classical
  obtain ⟨_,_,L,_,_,cover⟩ := construct
  have choice (C : Chart k n) :
      (∃ A : Poly k n, A≠0 ∧ ∀ x, eval x A≠0 → x∈C.carrier) ∨
      ∃ B : Poly k n, B≠0 ∧ ∀ x∈C.carrier, eval x B=0 := by
    by_cases e : C.carrier.Nonempty
    · obtain ⟨z,hz⟩ := e
      by_cases h : ∃ f∈C.equations, f≠0
      · obtain ⟨f,mf,nf⟩ := h
        exact Or.inr ⟨f,nf,fun _ hx ↦ hx.1 _ mf⟩
      · push Not at h
        have prod (x : Vec k n) : eval x C.inequations.prod≠0 ↔ ∀ f∈C.inequations, eval x f≠0 := by
          rw [map_list_prod,ne_eq,List.prod_eq_zero_iff]; simp
        exact Or.inl ⟨C.inequations.prod,fun zero ↦ (prod z).mpr hz.2 (by rw [zero,map_zero]),
          fun x hx ↦ ⟨fun f mf ↦ h f mf ▸ map_zero _,(prod x).mp hx⟩⟩
    · exact Or.inr ⟨1,one_ne_zero,fun x hx ↦ (e ⟨x,hx⟩).elim⟩
  by_contra! none
  have van (i : Fin L.length) : ∃ B : Poly k n, B≠0 ∧ ∀ x∈(L.get i).carrier, eval x B=0 := by
    apply (choice (L.get i)).resolve_left
    rintro ⟨A,nA,hit⟩
    obtain ⟨x,good,bad⟩ := none A nA
    exact bad (cover ▸ ⟨L.get i,List.get_mem ..,hit x good⟩)
  choose B nonzero vanish using van
  obtain ⟨x,hx,good⟩ := dense (∏ i, B i) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonzero i)
  rw [cover] at hx
  obtain ⟨C,hC,xC⟩ := hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hC
  rw [map_prod] at good
  exact (Finset.prod_ne_zero_iff.mp good i (Finset.mem_univ _)) (vanish i x xC)

private theorem spanningFrames_constructible [IsAlgClosed k] (J : Ideal (Poly k n))
    (e : Fin r ⊕ Fin s ≃ Fin n) :
    ∃ b, complexity {W : Vec k (r*s) | ∃ Y : Mat k r, Y.det≠0 ∧ ∀ i, chartSectionMap e W (Y.row i)∈zeroLocus k J} b := by
  classical
  obtain ⟨G,gen⟩ := J.fg_of_isNoetherianRing
  let w (j : Fin (r*s)) : Poly k (r*s+r*r) := X (j.castAdd (r*r))
  let T : Mat (Poly k (r*s+r*r)) r := Matrix.of fun i j ↦ X ((finProdFinEquiv (i,j)).natAdd (r*s))
  let f (i : Fin r) := T.row i ᵥ* containedSpaceFrame e w
  let C : Chart k (r*s+r*r) := ⟨(List.ofFn fun i ↦ G.toList.map (aeval (f i))).flatten,[T.det]⟩
  have mat (W : Vec k (r*s)) (v : Vec k (r*r)) : T.map (eval (Fin.append W v))=entryMatrix v := by
    ext i j
    simp [T,Matrix.map_apply,entryMatrix]
  have values (W : Vec k (r*s)) (v : Vec k (r*r)) (i : Fin r) (g : Poly k n) :
      eval (Fin.append W v) (aeval (f i) g)=eval (chartSectionMap e W ((entryMatrix v).row i)) g := by
    change aeval (R:=k) (Fin.append W v) (aeval (f i) g)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    apply congrArg (fun z ↦ eval z g)
    rw [←containedSpaceFrame_value]
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j <;> simp [w,T,f,entryMatrix,containedSpaceFrame,Matrix.vecMul,dotProduct,Matrix.one_apply,mul_ite]
  have fibre (W : Vec k (r*s)) (v : Vec k (r*r)) : Fin.append W v∈C.carrier ↔
      (entryMatrix v).det≠0 ∧ ∀ i, chartSectionMap e W ((entryMatrix v).row i)∈zeroLocus k J := by
    have mask : eval (Fin.append W v) T.det=(entryMatrix v).det := by rw [RingHom.map_det]; exact congrArg Matrix.det (mat W v)
    have chart : Fin.append W v∈C.carrier ↔
        (∀ i, ∀ g∈G, eval (Fin.append W v) (aeval (f i) g)=0) ∧ (entryMatrix v).det≠0 := by
      simp [C,Chart.carrier,mask]
    rw [chart,←gen,zeroLocus_span]
    simp only [values,aeval_eq_eval,Finset.mem_coe,Set.mem_ofPred_eq,and_comm]
  obtain ⟨b,bounded⟩ := C.exists_bound
  obtain ⟨a,proj⟩ := nonemptyFibre_complexity (r*s) (r*r) (r*s+r*r+b+1)
  refine ⟨a,?_⟩
  have base := proj k C.carrier ((Chart.complexity_carrier bounded).enlarge (by omega))
  convert base using 1
  ext W
  constructor
  · rintro ⟨Y,ny,on⟩
    let v (j : Fin (r*r)) := Y (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    have eq : entryMatrix v=Y := by ext i j; simp only [entryMatrix,Matrix.of_apply,v,Equiv.symm_apply_apply]
    exact ⟨v,(fibre W v).mpr (eq ▸ And.intro ny on)⟩
  · rintro ⟨v,hv⟩
    exact ⟨_,(fibre W v).mp hv⟩

/-- In every Grassmann chart of the complementary dimension there is a
nonempty principal open on which the sections of the original set span.
The same basis works for every closed component that contains the set. -/
theorem spanningSection_principalOpen [IsAlgClosed k] [CharZero k] {Z : Set (Vec k n)}
    (closed : zeroLocus k (vanishingIdeal k Z)=Z) (prime : (vanishingIdeal k Z).IsPrime)
    (span : Submodule.span k Z=⊤) (dim : affineDim Z=d) (size : d+c=n)
    (e : Fin (c+1) ⊕ Fin s ≃ Fin n) :
    ∃ A : Poly k ((c+1)*s), A≠0 ∧ ∀ W, eval W A≠0 →
      ∃ Y : Mat k (c+1), Y.det≠0 ∧ ∀ i, chartSectionMap e W (Y.row i)∈Z := by
  apply principalOpen_of_denseConstructible (U:={W | ∃ Y : Mat k (c+1), Y.det≠0 ∧ ∀ i, chartSectionMap e W (Y.row i)∈Z})
  · simpa only [closed] using spanningFrames_constructible (vanishingIdeal k Z) e
  · intro A nz
    obtain ⟨W,Y,keep,unit,on⟩ := spanningSecant_inOpen prime span dim size e A nz
    exact ⟨W,⟨Y,unit,on⟩,keep⟩

end DimensionGrowth
