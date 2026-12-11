/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourProjectedLevels

/-! The complete five coordinates satisfy q₀q₁ = l². A kernel point
on this quadric either gives an exterior base point or has zero second
coordinate. This determines the finite-level open of the count with a base line and isolated points. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.LinePoint
open PlaneConicFour
variable {k : Type} [Field k]

private theorem squarePair (v t : Vec k 3) (b : Vec k 3) :
    dot b ((vecMulVec v v)*ᵥt)=(v ⬝ᵥ b)*(v ⬝ᵥ t) := by
  change b ⬝ᵥ ((vecMulVec v v)*ᵥt)=_
  rw [vecMulVec_mulVec,dotProduct_smul,dotProduct_comm b v]
  rfl

theorem squareRelation (v : Vec k 3) (d : Vec k 5) :
    completeRelation (vecMulVec v v) d=d 0*d 1-(v ⬝ᵥ Fin.tail (Fin.tail d))^2 := by
  rw [completeRelation,squareQuad]

theorem squareRelationPolar (v : Vec k 3) (d : Vec k 5) (z : Vec k 4) :
    relationPolar (vecMulVec v v) d (planeConicFiveValues (vecMulVec v v) z)=
      d 1*(v ⬝ᵥ Fin.tail z)^2+d 0*(z 0)^2-2*(v ⬝ᵥ Fin.tail (Fin.tail d))*(z 0)*(v ⬝ᵥ Fin.tail z) := by
  change quad (vecMulVec v v) (Fin.tail z)*d 1+d 0*(z 0*z 0)-
    2*dot (Fin.tail (Fin.tail d)) ((vecMulVec v v)*ᵥ(z 0 • Fin.tail z))=_
  rw [squareQuad,squarePair,dotProduct_smul,smul_eq_mul];ring

/-- A kernel vector on the cone is read directly in source coordinates
after multiplication by its second coordinate. -/
theorem kernelPoint (v : Vec k 3) (d : Vec k 5) (on : completeRelation (vecMulVec v v) d=0) :
    planeConicFiveValues (vecMulVec v v) (Fin.tail d)=d 1 • d := by
  rw [squareRelation,sub_eq_zero] at on
  funext i
  cases i using Fin.cases with
  | zero => change quad (vecMulVec v v) _=d 1*d 0;rw [squareQuad,←on,mul_comm]
  | succ i => rfl

/-- A projection centre in the radical of the complete relation would
make the map constant on a parallel affine line through every point. -/
theorem kernel_not_radical [Infinite k] (M : NormalForms k 4 4) (gen : M.genericallyFinite)
    (v : Vec k 3) (e : Vec k 4 ≃ₗ[k] Vec k 4) (N : Matrix (Fin 4) (Fin 5) k)
    (values : ∀ z,M.mapValue (e z)=N*ᵥplaneConicFiveValues (vecMulVec v v) z)
    (d : Vec k 5) (nd : d≠0) (ker : N.mulVecLin d=0) :
    d 0≠0 ∨ d 1≠0 ∨ v ⬝ᵥ Fin.tail (Fin.tail d)≠0 := by
  by_contra! z
  obtain ⟨d₀,d₁,ortho⟩ := z
  let u := Fin.tail d
  have u₀ : u 0=0 := d₁
  have nu : u≠0 := by
    intro h;apply nd;funext i;cases i using Fin.cases with
    | zero => exact d₀
    | succ j => exact congrFun h j
  let A := vecMulVec v v
  have translates (x : Vec k 4) (a : k) :
      planeConicFiveValues A (x+a • u)=planeConicFiveValues A x+(x 0*a) • d := by
    funext i
    cases i using Fin.cases with
    | zero =>
      change quad A (Fin.tail x+a • Fin.tail u)=quad A (Fin.tail x)+x 0*a*d 0
      rw [squareQuad,squareQuad,dotProduct_add,dotProduct_smul,ortho,d₀];simp
    | succ j =>
      change (x 0+a*u 0)*(x j+a*u j)=x 0*x j+x 0*a*u j
      rw [u₀,mul_zero,add_zero];ring
  obtain ⟨g,⟨t,hit⟩,finite⟩ := gen
  let line (a:k) := e (e.symm t+a • u)
  have inc : Set.range line⊆M.fiber (M.mapValue t) := by
    rintro _ ⟨a,rfl⟩
    change M.mapValue (e (e.symm t+a • u))=M.mapValue t
    rw [values,translates,mulVec_add,mulVec_smul,show N*ᵥd=0 from ker,smul_zero,add_zero,←values,e.apply_symm_apply]
  have inj : Function.Injective line := fun a b h ↦ smul_left_injective k nu (add_left_cancel (e.injective h))
  exact (Set.infinite_range_of_injective inj) ((finite _ hit).subset inc)

/-- With only the base line, all affine output levels on the complement
of the contracted hyperplane are finite, including the zero level. -/
theorem contractedSingleLevel [Infinite k] (M : NormalForms k 4 4) (gen : M.genericallyFinite)
    (v : Vec k 3) (e : Vec k 4 ≃ₗ[k] Vec k 4) (N : Matrix (Fin 4) (Fin 5) k)
    (values : ∀ z,M.mapValue (e z)=N*ᵥplaneConicFiveValues (vecMulVec v v) z)
    (d : Vec k 5) (nd : d≠0) (ker : N.mulVecLin.ker=k ∙ d)
    (off : ∀ x : Vec k 4,x 0≠0 → M.mapValue (e x)≠0) (w : Vec k 4) :
    {z : Vec k 4 | z 0≠0 ∧ M.mapValue (e z)=w}.Finite := by
  let A := vecMulVec v v
  have killed : N.mulVecLin d=0 := (ker ▸ Submodule.mem_span_singleton_self d : d∈N.mulVecLin.ker)
  rcases Set.eq_empty_or_nonempty {z : Vec k 4 | z 0≠0 ∧ M.mapValue (e z)=w} with empty|⟨p,hp⟩
  · rw [empty];exact Set.finite_empty
  have proper : completeRelation A d≠0 ∨ relationPolar A d (planeConicFiveValues A p)≠0 := by
    by_cases on : completeRelation A d=0
    · right
      have b : d 1=0 := by
        by_contra nz
        apply off (Fin.tail d) nz
        rw [values,kernelPoint v d on,mulVec_smul,show N*ᵥd=0 from killed,smul_zero]
      have oc := on
      rw [squareRelation,b,mul_zero,zero_sub,neg_eq_zero,sq_eq_zero_iff] at oc
      have a := (kernel_not_radical M gen v e N values d nd killed).resolve_right
        (fun h ↦ h.elim (· b) (· oc))
      rw [squareRelationPolar,b,oc]
      simpa using mul_ne_zero a (pow_ne_zero 2 hp.1)
    · exact Or.inl on
  apply (projectedLevel_finite A (IsSymm.ext fun _ _ ↦ mul_comm ..) N d (planeConicFiveValues A p) ker
    (proper.imp_right Or.inl)).subset
  rintro z ⟨nz,val⟩
  exact ⟨nz,(values z).symm.trans (val.trans (hp.2.symm.trans (values p)))⟩

/-- At an exterior base point the second open is its span with the
base line. In adapted coordinates its equation is the binary minor
of the marked square and plane coordinates at the two points. -/
theorem contractedExteriorLevel (M : NormalForms k 4 4)
    (v : Vec k 3) (e : Vec k 4 ≃ₗ[k] Vec k 4) (N : Matrix (Fin 4) (Fin 5) k)
    (values : ∀ z,M.mapValue (e z)=N*ᵥplaneConicFiveValues (vecMulVec v v) z)
    (p : Vec k 4) (ker : N.mulVecLin.ker=k ∙ planeConicFiveValues (vecMulVec v v) p)
    (w : Vec k 4) : {z : Vec k 4 | z 0≠0 ∧ p 0*(v ⬝ᵥ Fin.tail z)≠z 0*(v ⬝ᵥ Fin.tail p) ∧ M.mapValue (e z)=w}.Finite := by
  let A := vecMulVec v v
  let d := planeConicFiveValues A p
  let S := {z : Vec k 4 | z 0≠0 ∧ p 0*(v ⬝ᵥ Fin.tail z)≠z 0*(v ⬝ᵥ Fin.tail p) ∧ M.mapValue (e z)=w}
  rcases S.eq_empty_or_nonempty with empty|⟨x,hx⟩
  · change S.Finite;rw [empty];exact Set.finite_empty
  have pr : relationPolar A d (planeConicFiveValues A x)≠0 := by
    rw [squareRelationPolar]
    change p 0*p 0*(v ⬝ᵥ Fin.tail x)^2+quad A (Fin.tail p)*(x 0)^2-2*(v ⬝ᵥ (p 0 • Fin.tail p))*x 0*(v ⬝ᵥ Fin.tail x)≠0
    rw [squareQuad,dotProduct_smul,smul_eq_mul]
    convert pow_ne_zero 2 (sub_ne_zero.mpr hx.2.1) using 1
    ring
  apply (projectedLevel_finite A (IsSymm.ext fun _ _ ↦ mul_comm ..) N d (planeConicFiveValues A x) ker (Or.inr (Or.inl pr))).subset
  rintro z ⟨nz,_,val⟩
  exact ⟨nz,(values z).symm.trans (val.trans (hx.2.2.symm.trans (values x)))⟩

end DimensionGrowth.LinePoint
