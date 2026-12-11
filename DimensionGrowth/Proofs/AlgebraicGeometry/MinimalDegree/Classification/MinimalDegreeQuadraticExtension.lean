/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeLinearNormality

/-! A quadratic integral coordinate and a single denominator suffice
for the finite birational projection tested by linear normality. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n d δ : ℕ}

/-- A monic quadratic reduces the whole homogeneous coordinate algebra
to the span of one and the new coordinate. An inverse with a single
denominator provides a conductor for this entire algebra. -/
theorem quadraticTail_finiteConductor (J : Ideal (Poly k (n+1))) (D N A B : Poly k n)
    (nd : projectionTailMap J D≠0) (inv : projectionTailMap J D*Ideal.Quotient.mk J (X 0)=projectionTailMap J N)
    (quad : Ideal.Quotient.mk J (X 0)^2=projectionTailMap J A*Ideal.Quotient.mk J (X 0)+projectionTailMap J B) :
    let S := (projectionTailMap J).range
    Module.Finite S (Poly k (n+1) ⧸ J) ∧ ∃ b : S,b≠0 ∧ ∀ z : Poly k (n+1) ⧸ J,b.val*z∈S := by
  classical
  intro S
  let R := Poly k (n+1) ⧸ J
  let q := Ideal.Quotient.mkₐ k J
  let φ := projectionTailMap J
  let w := q (X 0)
  let a : S := ⟨φ A,A,rfl⟩
  let b : S := ⟨φ B,B,rfl⟩
  have normalized (r : R) : ∃ u v : S,r=u.val+v.val*w := by
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective r
    change ∃ u v : S, q g=u.val+v.val*w
    induction g using MvPolynomial.induction_on with
    | C c => exact ⟨⟨q (C c),C c,by simp [projectionTailMap,q]⟩,0,by simp⟩
    | add f g hf hg =>
      obtain ⟨u,v,hu⟩ := hf
      obtain ⟨r,s,hr⟩ := hg
      refine ⟨u+r,v+s,?_⟩
      rw [map_add,hu,hr]
      change _=u.val+r.val+(v.val+s.val)*w
      ring
    | mul_X f i hf =>
      obtain ⟨u,v,hu⟩ := hf
      rw [map_mul,hu]
      cases i using Fin.cases with
      | zero =>
        refine ⟨v*b,u+v*a,?_⟩
        change (u.val+v.val*w)*w=v.val*b.val+(u.val+v.val*a.val)*w
        have hw : w^2=a.val*w+b.val := quad
        linear_combination v.val*hw
      | succ i =>
        let s : S := ⟨q (X i.succ),X i,by simp [projectionTailMap,q]⟩
        refine ⟨u*s,v*s,?_⟩
        change (u.val+v.val*w)*s.val=u.val*s.val+v.val*s.val*w
        ring
  let lin := Fintype.linearCombination S ![(1 : R),w]
  have onto : Function.Surjective lin := by
    intro z
    obtain ⟨u,v,repr⟩ := normalized z
    refine ⟨![u,v],?_⟩
    rw [show lin ![u,v]=u • (1:R)+v • w by simp [lin,Fintype.linearCombination_apply,Fin.sum_univ_two]]
    change u.val*1+v.val*w=z
    rw [mul_one]; exact repr.symm
  refine ⟨Module.Finite.of_surjective lin onto,⟨φ D,D,rfl⟩,fun eq ↦ nd (congrArg Subtype.val eq),?_⟩
  intro z
  obtain ⟨u,v,repr⟩ := normalized z
  have h : φ D*w=φ N := inv
  have eq : φ D*z=φ D*u.val+v.val*φ N := by rw [repr,←h]; ring
  exact eq ▸ S.add_mem (S.mul_mem ⟨D,rfl⟩ u.property) (S.mul_mem v.property ⟨N,rfl⟩)

/-- For a minimal-degree target the above integral coordinate is
already a linear combination of the original coordinates. -/
theorem minimalDegree_quadraticTail_linear [IsAlgClosed k] [CharZero k]
    (J : Ideal (Poly k (n+1))) (pj : IsProjectiveIdeal J) (I : Ideal (Poly k n)) (pi : IsProjectiveIdeal I)
    (ker : RingHom.ker (projectionTailMap J).toRingHom=I) (span : Submodule.span k (zeroLocus k I)=⊤)
    (degree : DimDegree I d δ) (size : d+δ=n) (D N A B : Poly k n)
    (nd : projectionTailMap J D≠0) (inv : projectionTailMap J D*Ideal.Quotient.mk J (X 0)=projectionTailMap J N)
    (quad : Ideal.Quotient.mk J (X 0)^2=projectionTailMap J A*Ideal.Quotient.mk J (X 0)+projectionTailMap J B) :
    ∃ L : Poly k n,L.IsHomogeneous 1 ∧ Ideal.Quotient.mk J (X 0)=projectionTailMap J L := by
  classical
  let M : Matrix (Fin n) (Fin (n+1)) ℤ := fun i j ↦ if j=i.succ then 1 else 0
  have row (i) : projectionForms (k:=k) M i=X i.succ := by
    simp [M,projectionForms,linForm,apply_ite,ite_mul]
  have eq : projectionMap J M=projectionTailMap J := by
    ext i : 1
    simp [projectionMap,projectionTailMap,row]
  have sub : projectionAlgebra J (projectionForms M)=(projectionTailMap J).range := (projectionMap_range J M).symm.trans (congrArg AlgHom.range eq)
  obtain ⟨finite,cond⟩ := quadraticTail_finiteConductor J D N A B nd inv quad
  exact projectionTail_linear_of_degenerate J pj.2.1 I ker span
    (minimalDegree_projection_degenerate J pj M I pi (eq ▸ ker) degree size (sub ▸ finite) (sub ▸ cond))

end DimensionGrowth
