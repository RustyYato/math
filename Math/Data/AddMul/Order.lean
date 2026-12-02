module

public import Math.Order.Defs
public import Math.Data.AddMul.Defs

namespace Math

public instance [LE α] [LT α] [h: IsPreorder α] : IsPreorder (AddOfMul α) := h
public instance [LE α] [LT α] [h: IsPartialOrder α] : IsPartialOrder (AddOfMul α) := h
public instance [LE α] [LT α] [h: IsLinearOrder α] : IsLinearOrder (AddOfMul α) := h
public instance [LE α] [LT α] [h: IsPreorder α] : IsPreorder (MulOfAdd α) := h
public instance [LE α] [LT α] [h: IsPartialOrder α] : IsPartialOrder (MulOfAdd α) := h
public instance [LE α] [LT α] [h: IsLinearOrder α] : IsLinearOrder (MulOfAdd α) := h
