// Licensed to the .NET Foundation under one or more agreements.
// The .NET Foundation licenses this file to you under the MIT license.

using System;
using System.Runtime.CompilerServices;
using Xunit;

// Original method has stackalloc, osr does not

public class OriginalStackalloc
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    public static unsafe int F(int from, int to, int s)
    {
        int* result = stackalloc int[s];
        *result = 0;
        for (int i = from; i < to; i++)
        {
            *result += i;
        }
        return *result;
    }

    // Small fixed-size stackallocs outside loops become locals at Tier0,
    // so these methods can have patchpoints.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public static unsafe int G(int from, int to)
    {
        int* result = stackalloc int[4];
        result[0] = 0;
        result[3] = 7;
        for (int i = from; i < to; i++)
        {
            result[0] += i;
        }
        return result[0] + result[3];
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static int H(bool b, int n)
    {
        Span<long> s = b ? stackalloc long[2] : stackalloc long[4];
        s[0] = 0;
        for (int i = 0; i < n; i++)
        {
            s[0] += i;
        }
        return (int)s[0] + s.Length;
    }

    // Size is not a constant at the localloc.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public static unsafe int J(bool b, int n)
    {
        int* result = stackalloc int[b ? 2 : 4];
        result[0] = 0;
        for (int i = 0; i < n; i++)
        {
            result[0] += i;
        }
        return result[0];
    }

    [Fact]
    public static int TestEntryPoint()
    {
        Console.WriteLine($"starting sum");
        int result = F(0, 1_000_000, 1);
        Console.WriteLine($"done, sum is {result}");
        return (result == 1783293664) ? 100 : -1;
    }

    [Fact]
    public static int TestFixedSize()
    {
        bool ok = (G(0, 1_000_000) == 1783293671) &&
                  (H(true, 1_000_000) == 1783293666) &&
                  (H(false, 1_000_000) == 1783293668) &&
                  (J(false, 1_000_000) == 1783293664);
        return ok ? 100 : -1;
    }
}
