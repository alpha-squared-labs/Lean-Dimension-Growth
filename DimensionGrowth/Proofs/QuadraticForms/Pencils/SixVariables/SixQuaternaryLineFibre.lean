/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixQuaternaryLineCoordinates

/-! The possible extra base point and the two strictly nonzero endpoint
conditions on the base plane of the six-output quadratic system. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem baseLineQuadraticValue_zero (t : Vec k 4) :
    baseLineQuadraticValue t=0 ↔ t 0=0 ∧ t 1=0 := by
  constructor
  · intro h
    exact ⟨pow_eq_zero_iff (by decide : 2≠0) |>.mp (congrFun h 0),
      pow_eq_zero_iff (by decide : 2≠0) |>.mp (congrFun h 2)⟩
  · rintro ⟨h₀,h₁⟩
    funext i; fin_cases i <;> simp [baseLineQuadraticValue,h₀,h₁]

private theorem baseLinePivot (p t : Vec k 4) (j : Fin 4) {c : k} (nc : c≠0) (np : p j≠0)
    (eq : ∀ i,t j*t i=c*(p j*p i)) : t∈k ∙ p := by
  have nt : t j≠0 := fun zero ↦ (mul_ne_zero nc (mul_ne_zero np np)) (by simpa [zero] using (eq j).symm)
  refine Submodule.mem_span_singleton.mpr ⟨c*p j/t j,funext fun i ↦ ?_⟩
  change c*p j/t j*p i=t i
  field_simp
  linear_combination -(eq i)

private theorem baseLineValue_proportional (p t : Vec k 4) (active : p 0≠0 ∨ p 1≠0)
    {c : k} (nc : c≠0) (eq : baseLineQuadraticValue t=c • baseLineQuadraticValue p) : t∈k ∙ p := by
  rcases active with n₀ | n₁
  · apply baseLinePivot p t 0 nc n₀
    intro i; fin_cases i
    · have h : t 0^2=c*p 0^2 := congrFun eq 0
      change t 0*t 0=c*(p 0*p 0)
      rw [←pow_two,←pow_two]
      exact h
    · exact congrFun eq 1
    · exact congrFun eq 3
    · exact congrFun eq 4
  · apply baseLinePivot p t 1 nc n₁
    intro i; fin_cases i
    · change t 1*t 0=c*(p 1*p 0)
      rw [mul_comm (t 1),mul_comm (p 1)]
      exact congrFun eq 1
    · have h : t 1^2=c*p 1^2 := congrFun eq 2
      change t 1*t 1=c*(p 1*p 1)
      rw [←pow_two,←pow_two]
      exact h
    · exact congrFun eq 5
    · exact congrFun eq 6

theorem baseLineQuotient_kernel (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (p : Vec k 4) (np : p 0≠0 ∨ p 1≠0) (base : A (baseLineQuadraticValue p)=0) :
    A.ker=k ∙ baseLineQuadraticValue p := by
  have nz : baseLineQuadraticValue p≠0 := fun z ↦ np.elim (· ((baseLineQuadraticValue_zero p).mp z).1)
    (· ((baseLineQuadraticValue_zero p).mp z).2)
  exact (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr base)
    (by rw [one,finrank_span_singleton nz])).symm

/-- Once an off-plane zero exists it determines the whole possible second
vector line. In particular all off-plane base directions are proportional. -/
theorem baseLineQuotient_zeroFibre (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (p : Vec k 4) (np : p 0≠0 ∨ p 1≠0) (base : A (baseLineQuadraticValue p)=0) (t : Vec k 4) :
    A (baseLineQuadraticValue t)=0 ↔ (t 0=0 ∧ t 1=0) ∨ t∈k ∙ p := by
  constructor
  · intro zero
    by_cases inactive : t 0=0 ∧ t 1=0
    · exact Or.inl inactive
    have mem : baseLineQuadraticValue t∈A.ker := zero
    rw [baseLineQuotient_kernel A one p np base] at mem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    have nc : c≠0 := fun z ↦ inactive ((baseLineQuadraticValue_zero t).mp (by simpa [z] using hc.symm))
    exact Or.inr (baseLineValue_proportional p t np nc hc.symm)
  · rintro (off | on)
    · rw [(baseLineQuadraticValue_zero t).mpr off,map_zero]
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp on
    have scale : baseLineQuadraticValue (a • p)=a^2 • baseLineQuadraticValue p := by
      funext i; fin_cases i <;> simp [baseLineQuadraticValue] <;> ring
    rw [scale,map_smul,base,smul_zero]

/-- The four mixed coordinates of the derivative restricted to the base plane. -/
def baseLineMixedMap (p : Vec k 4) : Vec k 2 →ₗ[k] Vec k 7 where
  toFun z := ![0,0,0,p 0*z 0,p 0*z 1,p 1*z 0,p 1*z 1]
  map_add' z w := by funext i; fin_cases i <;> simp [mul_add]
  map_smul' a z := by funext i; fin_cases i <;> simp <;> ring

/-- At the possible extra zero, quotienting preserves both mixed
coordinates on the base plane because its kernel has a nonzero square
coordinate. -/
theorem baseLineQuotient_transverse_injective (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (p : Vec k 4) (np : p 0≠0 ∨ p 1≠0) (base : A (baseLineQuadraticValue p)=0) :
    Function.Injective (A.comp (baseLineMixedMap p)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have member : baseLineMixedMap p z∈A.ker := hz
  rw [baseLineQuotient_kernel A one p np base] at member
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp member
  rcases np with h | h
  · have zero := (mul_eq_zero.mp (congrFun ha 0 : a*p 0^2=0)).resolve_right (pow_ne_zero _ h)
    have vanish : baseLineMixedMap p z=0 := by simpa [zero] using ha.symm
    funext i; fin_cases i
    · exact (mul_eq_zero.mp (congrFun vanish 3 : p 0*z 0=0)).resolve_left h
    · exact (mul_eq_zero.mp (congrFun vanish 4 : p 0*z 1=0)).resolve_left h
  · have zero := (mul_eq_zero.mp (congrFun ha 2 : a*p 1^2=0)).resolve_right (pow_ne_zero _ h)
    have vanish : baseLineMixedMap p z=0 := by simpa [zero] using ha.symm
    funext i; fin_cases i
    · exact (mul_eq_zero.mp (congrFun vanish 5 : p 1*z 0=0)).resolve_left h
    · exact (mul_eq_zero.mp (congrFun vanish 6 : p 1*z 1=0)).resolve_left h

/-- The quadratic output on the plane translated by a base displacement
is exactly the scalar multiple of its mixed derivative. -/
theorem baseLineQuotient_translatedValue (A : Vec k 7 →ₗ[k] Vec k 6)
    (p : Vec k 4) (base : A (baseLineQuadraticValue p)=0) (z : Vec k 2) (s : k) :
    A (baseLineQuadraticValue (baseLineCoordinates k z+s • p))=s • A (baseLineMixedMap p z) := by
  have expand : baseLineQuadraticValue (baseLineCoordinates k z+s • p)=
      s^2 • baseLineQuadraticValue p+s • baseLineMixedMap p z := by
    funext i; fin_cases i <;> simp [baseLineCoordinates,baseLineMixedMap,baseLineQuadraticValue] <;> ring
  rw [expand,map_add,map_smul,map_smul,base,smul_zero,zero_add]

/-- At a centre on the plane and an off-plane base displacement, the two
endpoint masks simultaneously exclude exactly the zero centre. -/
theorem baseLineQuotient_endpointMask (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (p : Vec k 4) (np : p 0≠0 ∨ p 1≠0) (base : A (baseLineQuadraticValue p)=0)
    (z : Vec k 2) (ρ : k) (nρ : ρ≠0) (n₁ : ρ≠1) :
    let H := fun t ↦ A (baseLineQuadraticValue t)
    let T := baseLineCoordinates k z
    (H (T-ρ • p)≠0 ∧ H (T+(1-ρ) • p)≠0) ↔ z≠0 := by
  intro H T
  have val (s : k) : H (T+s • p)=s • A (baseLineMixedMap p z) := baseLineQuotient_translatedValue A p base z s
  have inj := baseLineQuotient_transverse_injective A one p np base
  have zero : A (baseLineMixedMap p z)=0 ↔ z=0 := (A.comp (baseLineMixedMap p)).map_eq_zero_iff inj
  rw [sub_eq_add_neg,←neg_smul,val,val]
  simp only [ne_eq,smul_eq_zero,neg_eq_zero,nρ,sub_eq_zero,Ne.symm n₁,zero,false_or,and_self]

end DimensionGrowth
