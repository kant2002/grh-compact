import Lib.Adelic.Adeles.CoprimeValuation

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Complex embeddings of a totally complex field come in conjugate pairs. -/

open NumberField Polynomial ComplexEmbedding InfinitePlace Finset IsTotallyComplex


variable {E} [Field E] [IsTotallyComplex E]

@[simp] lemma conjugate_ne_self σ : @conjugate E _ σ ≠ σ := complexEmbedding_not_isReal _

@[to_additive] lemma prod_embeddings_eq_prod_pairs [NumberField E]
  [PlaceEmbedding E] {M} [CommMonoid M] (F : (E →+* ℂ) → M) : ∏ σ, F σ = ∏ v, F (Φ v) * F (conjugate
  (Φ v)) := by
  classical
  rw [← Fintype.prod_fiberwise (g := mk) (f := F)]
  congr 1
  ext v
  let a : {σ : E →+* ℂ // mk σ = v} := ⟨Φ v, mk_Φ v⟩
  let b : {σ : E →+* ℂ // mk σ = v} := ⟨conjugate (Φ v), mk_conjugate_eq (Φ v) ▸ mk_Φ v⟩
  apply Fintype.prod_eq_mul (f := fun i : {σ : E →+* ℂ // mk σ = v} => F i.val) a b
  · intro h
    exact conjugate_ne_self (Φ v) ((congrArg Subtype.val h).symm)
  · intro x hx
    rcases mk_eq_iff.1 (x.property.trans (mk_Φ v).symm) with h | h
    · exact (hx.1 (Subtype.ext h)).elim
    · have hxval : x.val = conjugate (Φ v) := by
        simpa [ComplexEmbedding.involutive_conjugate] using congrArg conjugate h
      exact (hx.2 (Subtype.ext hxval)).elim

omit [IsTotallyComplex E] in
lemma roots_map_conjugate (P : E[X]) σ : (P.map (conjugate σ)).roots = (P.map σ).roots.map star := by
  have h : P.map (conjugate σ) = (P.map σ).map (starRingEnd ℂ) := by
    rw [Polynomial.map_map]; rfl
  rw [h, (IsAlgClosed.splits (P.map σ)).roots_map (starRingEnd ℂ)]
  rfl
