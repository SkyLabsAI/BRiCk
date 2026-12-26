/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 *
 * SPDX-License-Identifier: MIT-0
 */

// The type checker accepts handlers and throw-expressions with dependent
// types.

struct E {
    E(const E &);
};

// The handler of `rvalue_reference<int &>` has the type `int &`.
template <class T>
void rvalue_reference() {
    try {
    } catch (T &&e) {
    }
}

template <class T>
void handlers() {
    try {
    } catch (T e) {
    } catch (const T &) {
    } catch (T *) {
    } catch (E e) {
    } catch (...) {
        throw;
    }
}

template <class T>
void throw_array(T (&a)[3]) {
    throw a;
}

template <class T>
void throw_value(T x) {
    throw x;
}

template <int N>
void throw_parameter() {
    throw N;
}

void instances(int (&a)[3]) {
    rvalue_reference<int &>();
    handlers<long>();
    throw_array(a);
    throw_value(1);
    throw_parameter<1>();
}
